# Qt 的非虚函数允许显式限定名绕过 CursorHost 的遮蔽。
# 构建前同时检查降级和直接滚动写入。仅检查 Guidance 生产源码。
file(GLOB_RECURSE sources "${ROOT}/src/*.h" "${ROOT}/src/*.hpp" "${ROOT}/src/*.cpp")
set(qt "Q(PlainTextEdit|TextEdit|TextBrowser|MarkdownTextEdit)")
set(ws "[ \t\r\n]*")
set(call "(setTextCursor|ensureCursorVisible|moveCursor|centerCursor|selectAll|find|insertPlainText|cursorRect|cursorForPosition|scrollToAnchor)")
set(track "(horizontal|vertical)ScrollBar${ws}\\(${ws}\\)${ws}->${ws}(setValue|setSliderPosition|setRange|setMaximum|setMinimum|triggerAction)${ws}\\(")
# clone is also an OS/ICU name, and Qt's own headers declare toPlainText.
# Never poison foreign headers with those macros. Check project calls here,
# including qualified member pointers and translation units without markdown.h.
set(violations "")
foreach(path IN LISTS sources)
  file(READ "${path}" source)
  # Remove comments and literals together so URLs do not hide later calls.
  set(nl "\n\r")
  string(REGEX REPLACE "\"([^\"\\\\${nl}]|\\\\.)*\"|'([^'\\\\${nl}]|\\\\.)*'|//[^${nl}]*|/\\*([^*]|\\*+[^*/])*\\*+/" " " source "${source}")
  if(source MATCHES "(\\.|->|::)${ws}(toMarkdown|fromMarkdown|setMarkdown|toPlainText|clone)([^A-Za-z0-9_]|$)")
    set(api "${CMAKE_MATCH_2}")
    if(api STREQUAL "clone")
      set(reason "loses empty leading blocks and list ownership. Use Markdown::snapshotDocument or Markdown::cloneDocument")
    elseif(api STREQUAL "toPlainText")
      set(reason "normalizes NBSP and soft breaks. Use raw units with explicit paragraph handling")
    else()
      set(reason "changes Markdown structure or spacing. Use Markdown::read or Markdown::write")
    endif()
    file(RELATIVE_PATH where "${ROOT}" "${path}")
    string(APPEND violations "static_assert(false, \"${where}: ${api} ${reason}\");\n")
  endif()
  # Qt's fragment path merges the first header and may reassign list
  # owners. Clipboard and external insertion must rebuild these locally.
  if(path MATCHES "/src/editor/(writingpage|markdownsourceedit|webcode|clipboardinput|selectionmime|office|editor)\\.h$"
     AND source MATCHES "(\\.|->|::)${ws}insertFragment([^A-Za-z0-9_]|$)")
    file(RELATIVE_PATH where "${ROOT}" "${path}")
    string(APPEND violations "static_assert(false, \"${where}: Qt fragment insertion can lose owner boundaries. Use Markdown::installContents.\");\n")
  endif()
  if(path MATCHES "/src/editor/(cursorhost|viewpoint)\\.h$")
    continue()
  endif()
  foreach(rule "${qt}${ws}(const${ws})?[*&]" "using[ \t]+[A-Za-z0-9_]+${ws}=${ws}${qt}${ws};" "typedef[ \t]+${qt}[ \t]" "QPointer${ws}<${ws}${qt}${ws}>"  "${qt}${ws}::${ws}${call}([^a-zA-Z0-9_]|$)" "${track}")
    if(source MATCHES "${rule}")
      message(FATAL_ERROR "${path} bypasses Viewpoint (${CMAKE_MATCH_0}). Use CursorHost / Viewpoint::locate.")
    endif()
  endforeach()
endforeach()
# Fail the normal application build, even when no tests are built.
if(DEFINED CHECKS)
  file(WRITE "${CHECKS}" "// Generated from production sources by ViewpointBoundary.cmake.\n${violations}")
elseif(violations)
  message(FATAL_ERROR "${violations}")
endif()
