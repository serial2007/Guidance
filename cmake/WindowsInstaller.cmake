cmake_minimum_required(VERSION 3.17)
if(NOT CONFIG STREQUAL "Release")
  message(FATAL_ERROR "Configure a Release build before creating the installer")
endif()
if(NOT ISCC)
  unset(ISCC)
  find_program(ISCC ISCC.exe HINTS "$ENV{LOCALAPPDATA}/Programs/Inno Setup 6"
               "$ENV{ProgramFiles\(x86\)}/Inno Setup 6")
endif()
if(NOT EXISTS "${ISCC}")
  message(FATAL_ERROR "Set -DGUIDANCE_ISCC=.../ISCC.exe to Inno Setup 6.7 or newer")
endif()
function(run)
  execute_process(COMMAND ${ARGV} RESULT_VARIABLE status)
  if(NOT status EQUAL 0)
    message(FATAL_ERROR "Packaging failed: ${ARGV0} (${status})")
  endif()
endfunction()

# Never package the build directory: it may contain private test data and backups.
string(RANDOM LENGTH 16 ALPHABET 0123456789abcdef token)
set(stage "${BUILD}/_setup-${token}")
if(EXISTS "${stage}")
  message(FATAL_ERROR "Staging path already exists")
endif()
set(dist "${BUILD}/dist")
file(MAKE_DIRECTORY "${stage}" "${dist}")
run("${CMAKE_COMMAND}" --install "${BUILD}" --config Release --component Runtime --prefix "${stage}")
set(APP "${stage}/Guidance.exe")
run("${DEPLOY}" --release --no-compiler-runtime --no-opengl-sw --translations zh_CN,en "${APP}")
get_filename_component(TOOLCHAIN_DIR "${DEPLOY}" DIRECTORY)
include("${CMAKE_CURRENT_LIST_DIR}/DeployWindows.cmake")
foreach(pair IN ITEMS ICU:icu ARCHIVE:libarchive ZLIB:zlib MD4C:md4c)
  string(REPLACE ":" ";" pair "${pair}")
  list(GET pair 0 dep)
  list(GET pair 1 name)
  get_filename_component(prefix "${${dep}_DIR}" DIRECTORY)
  # vcpkg stores copyright; MD4C distributions also ship LICENSE.md.
  foreach(notice IN ITEMS "${prefix}/share/${name}/copyright"
                          "${prefix}/share/licenses/${name}/LICENSE.md"
                          "${prefix}/share/${name}/LICENSE.md"
                          "${prefix}/LICENSE.md" "${prefix}/LICENSE")
    if(EXISTS "${notice}")
      file(COPY "${notice}" DESTINATION "${stage}/licenses/${name}")
      break()
    endif()
  endforeach()
endforeach()
foreach(required IN ITEMS Guidance.exe Qt6Core.dll Qt6Widgets.dll Qt6Svg.dll Qt6Qml.dll
        platforms/qwindows.dll iconengines/qsvgicon.dll imageformats/qsvg.dll
        msvcp140.dll vcruntime140.dll
        data/readings/ja.z data/readings/zh.z data/readings/ja-zh.z data/readings/ja-morph.z
        data/readings/ja-zh-extra.z data/readings/ja-zh-alias.z data/readings/ja-zh-reading.z
        data/readings/ja-numbers.z data/readings/ja-counts.z
        data/readings/en-zh.z data/readings/en-forms.z
        data/readings/variants.txt data/readings/simplified.txt
        data/syntax/core.js data/syntax/grammars.json data/syntax/tokens.js)
  if(NOT EXISTS "${stage}/${required}")
    message(FATAL_ERROR "Missing runtime dependency: ${required}")
  endif()
endforeach()
run("${ISCC}" /Qp "/DAppVersion=${VERSION}" "/DPayload=${stage}" "/O${dist}"
    "${SOURCE}/packaging/windows/Guidance.iss")
set(name Guidance-Setup-x64.exe)
file(SHA256 "${dist}/${name}" digest)
file(WRITE "${dist}/${name}.sha256" "${digest}  ${name}\n")
get_filename_component(expected "${BUILD}/_setup-${token}" ABSOLUTE)
get_filename_component(actual "${stage}" REALPATH)
if(actual STREQUAL expected AND NOT IS_SYMLINK "${stage}")
  file(REMOVE_RECURSE "${stage}")
endif()
