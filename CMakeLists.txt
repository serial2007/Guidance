cmake_minimum_required(VERSION 3.17)
# Choose the native default before CMake probes the compiler. Respect
# explicit toolchains, environment choices and existing build directories.
if(CMAKE_HOST_SYSTEM_NAME STREQUAL "Linux" AND CMAKE_SOURCE_DIR STREQUAL CMAKE_CURRENT_SOURCE_DIR
   AND NOT DEFINED CMAKE_CXX_COMPILER AND "$ENV{CXX}" STREQUAL ""
   AND NOT DEFINED CMAKE_TOOLCHAIN_FILE AND "$ENV{CMAKE_TOOLCHAIN_FILE}" STREQUAL "")
  find_program(GUIDANCE_CLANGXX NAMES clang++)
  if(GUIDANCE_CLANGXX)
    set(CMAKE_CXX_COMPILER "${GUIDANCE_CLANGXX}" CACHE FILEPATH "Native C++ compiler")
  endif()
endif()
project(Guidance VERSION 2026.12.27 LANGUAGES CXX)
set(GUIDANCE_VERSION "2027")
if(CMAKE_SYSTEM_NAME STREQUAL "Linux" AND CMAKE_INSTALL_PREFIX_INITIALIZED_TO_DEFAULT
   AND CMAKE_SOURCE_DIR STREQUAL PROJECT_SOURCE_DIR)
  set(CMAKE_INSTALL_PREFIX "/usr" CACHE PATH "Linux system installation prefix" FORCE)
endif()
if(NOT DEFINED GUIDANCE_FORMAT_VERSION)
  set(GUIDANCE_FORMAT_VERSION "20261221")
endif()
if(NOT GUIDANCE_FORMAT_VERSION MATCHES "^[0-9]+$")
  message(FATAL_ERROR "GUIDANCE_FORMAT_VERSION must contain only digits")
endif()
find_package(Qt6 6.5 REQUIRED COMPONENTS Widgets Svg PrintSupport Network Xml Concurrent)
find_package(ZLIB REQUIRED)
find_package(md4c CONFIG QUIET)
# Older MD4C packages export the library as md4c. Qt may wrap it in an
# INTERFACE target, which has no file directory for Windows deployment.
set(guidance_md4c_target md4c::md4c)
if(TARGET md4c)
  set(guidance_md4c_target md4c)
elseif(NOT TARGET md4c::md4c)
  find_path(MD4C_INCLUDE_DIR md4c.h REQUIRED)
  find_library(MD4C_LIBRARY NAMES md4c REQUIRED)
  add_library(md4c::md4c UNKNOWN IMPORTED)
  set_target_properties(md4c::md4c PROPERTIES IMPORTED_LOCATION "${MD4C_LIBRARY}"
    INTERFACE_INCLUDE_DIRECTORIES "${MD4C_INCLUDE_DIR}")
endif()
find_package(ICU REQUIRED COMPONENTS i18n uc)
find_package(LibArchive REQUIRED)
find_package(Threads REQUIRED)
if(MSVC)
  add_compile_options("$<$<COMPILE_LANGUAGE:CXX>:/utf-8;/bigobj;/Zc:__cplusplus>")
elseif(CMAKE_CXX_COMPILER_ID MATCHES "GNU|Clang" AND
       NOT CMAKE_CXX_FLAGS_RELEASE MATCHES "(^| )-O([0-3sgz]|fast)?( |$)")
  # Most toolchains already select -O3. Respect explicit optimization overrides.
  add_compile_options("$<$<CONFIG:Release>:-O3>")
endif()
if(WIN32)
  add_compile_definitions(NOMINMAX)
endif()
# Language data (readings, Chinese dictionaries, syntax grammars) is bulk data:
# keep it outside qrc and copy it beside the built executable; installed builds
# read it from the share directory instead.
set(GUIDANCE_LANGUAGE_DATA_DIR "${CMAKE_CURRENT_SOURCE_DIR}/third_party/languagedata")
set(GUIDANCE_LANGUAGE_BUILD_DIR "${CMAKE_BINARY_DIR}/data")
file(GLOB_RECURSE guidance_language_data_files CONFIGURE_DEPENDS
     "${GUIDANCE_LANGUAGE_DATA_DIR}/*")
set(guidance_language_stamp "${GUIDANCE_LANGUAGE_BUILD_DIR}/.copied")
add_custom_command(OUTPUT "${guidance_language_stamp}"
  COMMAND "${CMAKE_COMMAND}" -E make_directory "${GUIDANCE_LANGUAGE_BUILD_DIR}"
  COMMAND "${CMAKE_COMMAND}" -E copy_directory "${GUIDANCE_LANGUAGE_DATA_DIR}" "${GUIDANCE_LANGUAGE_BUILD_DIR}"
  COMMAND "${CMAKE_COMMAND}" -E touch "${guidance_language_stamp}"
  DEPENDS ${guidance_language_data_files} VERBATIM)
add_custom_target(GuidanceLanguageData ALL DEPENDS "${guidance_language_stamp}")

# https://github.com/pbek/qmarkdowntextedit @ 1cf4547b33ab3dbb29f4cf76a3a0ecbf3f8e2a98 (MIT)
set(md third_party/qmarkdowntextedit)
add_library(GuidanceSupport OBJECT
    resources/resources.qrc
    src/app/librarysearch.cpp
    src/cli/cli.cpp
    src/cli/commands.cpp
    src/cli/documentcli.cpp
    src/cli/query.cpp
    src/cli/notebookcli.cpp
    src/document/readings.cpp
    src/document/dictionary.cpp
    src/document/japanesereading.cpp
    src/document/ruby.cpp
    src/document/edit.cpp
    src/document/texsvg.cpp
    src/document/texinput.cpp
    src/document/texparser.cpp
    src/document/texenvironments.cpp
    src/document/texextensions.cpp
    src/document/documentcopy.cpp
    src/document/markdownreader.cpp
    src/document/markdownwriter.cpp
    src/document/sourceformat.cpp
    src/document/tablecss.cpp
    src/editor/codescroll.cpp
    src/editor/codesyntax.cpp
    src/editor/searchpattern.cpp
    src/storage/entryarchive.cpp
    src/storage/epub.cpp
    src/storage/pdfoutline.cpp
    src/storage/imagefiles.cpp
    src/storage/sessioncache.cpp
    src/storage/mdstore.cpp
    src/storage/durability.cpp
    src/storage/portable.cpp
    src/storage/fulltext.cpp
    src/storage/atlas.cpp
    src/storage/mount.cpp
    src/storage/relocate.cpp
    ${md}/qmarkdowntextedit.cpp
    ${md}/markdownhighlighter.cpp
    ${md}/qownlanguagedata.cpp
    ${md}/linenumberarea.h
    ${md}/qplaintexteditsearchwidget.cpp
    ${md}/qplaintexteditsearchwidget.ui
    ${md}/media.qrc)
set_target_properties(GuidanceSupport PROPERTIES AUTOMOC ON AUTOUIC ON AUTORCC ON)
target_include_directories(GuidanceSupport PUBLIC ${md} src)
target_compile_definitions(GuidanceSupport PUBLIC GUIDANCE_VERSION="${GUIDANCE_VERSION}"
    GUIDANCE_FORMAT_VERSION="${GUIDANCE_FORMAT_VERSION}"
    GUIDANCE_LANGUAGE_DATA_DIR="${GUIDANCE_LANGUAGE_DATA_DIR}")
target_link_libraries(GuidanceSupport PUBLIC Qt6::Widgets Qt6::Svg Qt6::PrintSupport Qt6::Network Qt6::Xml Qt6::Concurrent ICU::i18n ICU::uc Threads::Threads LibArchive::LibArchive ZLIB::ZLIB ${guidance_md4c_target})
if(WIN32)
  target_link_libraries(GuidanceSupport PUBLIC shell32 shlwapi dwmapi)
elseif(CMAKE_SYSTEM_NAME STREQUAL "Linux")
  find_package(Qt6 6.5 REQUIRED COMPONENTS DBus)
  target_link_libraries(GuidanceSupport PUBLIC Qt6::DBus)
endif()
target_compile_features(GuidanceSupport PUBLIC cxx_std_17)
file(GLOB_RECURSE viewpoint_sources CONFIGURE_DEPENDS
     "${CMAKE_CURRENT_SOURCE_DIR}/src/*.cpp" "${CMAKE_CURRENT_SOURCE_DIR}/src/*.h"
     "${CMAKE_CURRENT_SOURCE_DIR}/src/*.hpp")
set(viewpoint_guard "${CMAKE_CURRENT_BINARY_DIR}/viewpoint-boundary.cpp")
add_custom_command(OUTPUT "${viewpoint_guard}"
    COMMAND "${CMAKE_COMMAND}" "-DROOT=${CMAKE_CURRENT_SOURCE_DIR}" "-DCHECKS=${viewpoint_guard}"
            -P "${CMAKE_CURRENT_SOURCE_DIR}/cmake/ViewpointBoundary.cmake"
    DEPENDS ${viewpoint_sources} "${CMAKE_CURRENT_SOURCE_DIR}/cmake/ViewpointBoundary.cmake"
    VERBATIM)
add_library(GuidanceViewpointBoundary OBJECT "${viewpoint_guard}")
target_compile_features(GuidanceViewpointBoundary PRIVATE cxx_std_17)
add_dependencies(GuidanceSupport GuidanceViewpointBoundary)
add_executable(Guidance src/app/main.cpp)
target_link_libraries(Guidance PRIVATE GuidanceSupport)
add_dependencies(Guidance GuidanceLanguageData)
if(WIN32)
  enable_language(RC)
  target_include_directories(Guidance PRIVATE ${CMAKE_CURRENT_SOURCE_DIR})
  target_sources(Guidance PRIVATE resources/guidance.rc)
  target_compile_definitions(Guidance PRIVATE
    GUIDANCE_RELEASE_MAJOR=${PROJECT_VERSION_MAJOR} GUIDANCE_RELEASE_MINOR=${PROJECT_VERSION_MINOR}
    GUIDANCE_RELEASE_PATCH=${PROJECT_VERSION_PATCH} GUIDANCE_RELEASE_TEXT="${GUIDANCE_VERSION}")
  set_property(SOURCE resources/guidance.rc APPEND PROPERTY OBJECT_DEPENDS
               "${CMAKE_CURRENT_SOURCE_DIR}/resources/icons/breeze/kwrite.ico")
endif()
option(GUIDANCE_WINDOWS_CONSOLE "Keep a console window on Windows" OFF)
if(WIN32 AND NOT GUIDANCE_WINDOWS_CONSOLE)
  set_target_properties(Guidance PROPERTIES WIN32_EXECUTABLE TRUE)
  if(TARGET Qt6::EntryPoint)
    target_link_libraries(Guidance PRIVATE Qt6::EntryPoint)
  endif()
endif()

if(WIN32)
  option(GUIDANCE_DEPLOY_WINDOWS "Deploy runtime DLLs beside Guidance.exe" ON)
  if(GUIDANCE_DEPLOY_WINDOWS)
    get_filename_component(compiler_dir "${CMAKE_CXX_COMPILER}" DIRECTORY)
    add_custom_command(TARGET Guidance POST_BUILD
      COMMAND Qt6::windeployqt --compiler-runtime
              "$<IF:$<CONFIG:Debug>,--debug,--release>" "$<TARGET_FILE:Guidance>"
      COMMAND "${CMAKE_COMMAND}" "-DAPP=$<TARGET_FILE:Guidance>"
              "-DICU_DIR=$<TARGET_FILE_DIR:ICU::uc>"
              "-DARCHIVE_DIR=$<TARGET_FILE_DIR:LibArchive::LibArchive>"
              "-DMD4C_DIR=$<TARGET_FILE_DIR:${guidance_md4c_target}>"
              "-DZLIB_DIR=$<TARGET_FILE_DIR:ZLIB::ZLIB>"
              "-DTOOLCHAIN_DIR=${compiler_dir}"
              -P "${CMAKE_CURRENT_SOURCE_DIR}/cmake/DeployWindows.cmake"
      VERBATIM)
  endif()
endif()

# Verification is independent of CTest and never runs in the editor.
# Use a dedicated Ninja build even when invoked from another generator.
if(CMAKE_SYSTEM_NAME STREQUAL "Linux")
  add_custom_target(GuidanceVerify
      COMMAND python3 -B "${CMAKE_CURRENT_SOURCE_DIR}/verification/run.py"
              --build "${CMAKE_CURRENT_BINARY_DIR}/verification"
      COMMAND python3 -B "${CMAKE_CURRENT_SOURCE_DIR}/formal/check.py"
              --image "${CMAKE_CURRENT_BINARY_DIR}/verification"
      WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}"
      USES_TERMINAL VERBATIM)
endif()

option(GUIDANCE_BUILD_TESTS "Build editor regression tests" OFF)
if(GUIDANCE_BUILD_TESTS)
  enable_testing()
  # A separate reader for the Rocq/native comparison. It links the same
  # document objects and does not participate in constructing any proof.
  add_executable(GuidanceReader EXCLUDE_FROM_ALL formal/native_reader.cpp)
  target_link_libraries(GuidanceReader PRIVATE GuidanceSupport)
  find_package(Qt6 REQUIRED COMPONENTS Test)
  find_package(Python3 REQUIRED COMPONENTS Interpreter)
  add_test(NAME cli COMMAND "${Python3_EXECUTABLE}" "${CMAKE_CURRENT_SOURCE_DIR}/tests/cli.py"
           "$<TARGET_FILE:Guidance>")
  foreach(case IN ITEMS portable library)
    add_test(NAME ${case} COMMAND "${Python3_EXECUTABLE}" "${CMAKE_CURRENT_SOURCE_DIR}/tests/${case}.py" "$<TARGET_FILE:Guidance>")
  endforeach()
  if(WIN32)
    add_test(NAME windows-icon COMMAND "${Python3_EXECUTABLE}"
             "${CMAKE_CURRENT_SOURCE_DIR}/tests/windows_icon.py"
             "$<TARGET_FILE:Guidance>" "${CMAKE_CURRENT_SOURCE_DIR}/resources/icons/breeze/kwrite.ico")
  endif()
  set(test_tmp "${CMAKE_CURRENT_BINARY_DIR}/tmp")
  file(MAKE_DIRECTORY "${test_tmp}")
  add_test(NAME corpus-prepare COMMAND "${Python3_EXECUTABLE}"
           tests/make_corpus.py "${test_tmp}/corpus")
  set_tests_properties(corpus-prepare PROPERTIES
    WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}" FIXTURES_SETUP corpus)
  file(GLOB probes CONFIGURE_DEPENDS tests/probes/*.cpp)
  # Compile the editor once for all probes. CTest still starts a fresh process
  # per case, including when a probe re-launches itself as an external editor.
  function(guidance_probe_runner target)
    set(probe_declarations "")
    set(probe_cases "")
    foreach(src IN LISTS ARGN)
      get_filename_component(name "${src}" NAME_WE)
      string(MAKE_C_IDENTIFIER "${name}" id)
      string(APPEND probe_declarations "namespace ${id} { int run(int, char **); }\n")
      string(APPEND probe_cases "    {\"${name}\", ${id}::run},\n")
    endforeach()
    configure_file(tests/runner.cpp.in tests/${target}-runner.cpp @ONLY)
    add_executable(${target} "${CMAKE_CURRENT_BINARY_DIR}/tests/${target}-runner.cpp" ${ARGN})
    target_include_directories(${target} PRIVATE ${CMAKE_CURRENT_SOURCE_DIR})
    set_target_properties(${target} PROPERTIES UNITY_BUILD ON UNITY_BUILD_BATCH_SIZE 0
                          RUNTIME_OUTPUT_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}/tests")
    target_link_libraries(${target} PRIVATE GuidanceSupport Qt6::Test)
    add_dependencies(${target} GuidanceLanguageData)
  endfunction()
  guidance_probe_runner(GuidanceProbes ${probes})
  # Use the application compiler settings for timings. Keep the full
  # regression runner cheap to build and independent of performance runs.
  guidance_probe_runner(GuidanceBench tests/probes/interaction-latency-probe.cpp
                                      tests/probes/long-document-probe.cpp
                                      tests/probes/source-checkpoint-probe.cpp
                                      tests/zoom-benchmark.cpp)
  set_property(TARGET GuidanceBench PROPERTY EXCLUDE_FROM_ALL TRUE)
  target_compile_definitions(GuidanceProbes PRIVATE QT_FORCE_ASSERTS)
  if(MSVC)
    target_compile_options(GuidanceProbes PRIVATE /Od /we4715)
  elseif(CMAKE_CXX_COMPILER_ID MATCHES "GNU|Clang")
    target_compile_options(GuidanceProbes PRIVATE -O0 -g0 -Werror=return-type)
    if(MINGW AND CMAKE_CXX_COMPILER_ID STREQUAL "GNU")
      target_compile_options(GuidanceProbes PRIVATE -Wa,-mbig-obj)
    endif()
  endif()
  set(test_env "QT_QPA_PLATFORM=offscreen;TMPDIR=${test_tmp};TEMP=${test_tmp};TMP=${test_tmp};XDG_CACHE_HOME=${test_tmp}/cache;GUIDANCE_CORPUS_DIR=${test_tmp}/corpus")
  foreach(src IN LISTS probes)
    get_filename_component(name "${src}" NAME_WE)
    add_custom_target(${name})
    add_dependencies(${name} GuidanceProbes)
    add_test(NAME ${name} COMMAND GuidanceProbes)
    set_tests_properties(${name} PROPERTIES
      WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}" TIMEOUT 240
      ENVIRONMENT "${test_env};GUIDANCE_PROBE=${name}")
  endforeach()
  # Exercise both layouts in fresh processes. Keep native assertions on
  # the original cases and use the same input, output and pixel checks.
  foreach(probe IN ITEMS logical-selection selection-view history view-history reopen-view
                         outline-pane recent resize inline-zoom pinch-anchor zoom-cjk-formula
                         font-default-sync default-css code-layout reading-mode interaction-latency
                         table-column-width table-grid clipboard-image tab-grid file-style
                         formula-paste-default inline-formula-align formula-overlay-aspect standalone-alignment)
    add_test(NAME windowed-${probe} COMMAND GuidanceProbes)
    set_tests_properties(windowed-${probe} PROPERTIES
      WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}" TIMEOUT 240 LABELS "windowed"
      ENVIRONMENT "${test_env};GUIDANCE_PROBE=${probe}-probe;GUIDANCE_WINDOWED_EDIT=1")
  endforeach()
  # The default offscreen screen caps the formula input at a small height.
  # Exercise its full expansion at the bottom of a right-aligned document.
  file(GENERATE OUTPUT "${CMAKE_CURRENT_BINARY_DIR}/large-screen.json" CONTENT
       [=[{"screens":[{"name":"large","width":4096,"height":2400,"logicalDpi":96,"logicalBaseDpi":96,"dpr":1}]}]=])
  foreach(scale IN ITEMS 1 1.25 1.5)
    add_test(NAME windowed-formula-screen-${scale} COMMAND GuidanceProbes
             -platform offscreen:configfile=large-screen.json)
    set_tests_properties(windowed-formula-screen-${scale} PROPERTIES
      WORKING_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}" TIMEOUT 120 LABELS "windowed"
      ENVIRONMENT "${test_env};GUIDANCE_PROBE=typed-markup-probe;QT_SCALE_FACTOR=${scale};GUIDANCE_WINDOWED_EDIT=1;GUIDANCE_LARGE_SCREEN=1")
  endforeach()
  # Compare real backing-store pixels across child focus and toolbar changes.
  foreach(probe IN ITEMS formula-dialog-zoom reading-mode inline-exit list-composition)
    foreach(mode IN ITEMS 0 1)
      set(name ${probe}-1.65-${mode})
      add_test(NAME ${name} COMMAND GuidanceProbes)
      set_tests_properties(${name} PROPERTIES
        WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}" TIMEOUT 120 LABELS "typography"
        ENVIRONMENT "${test_env};GUIDANCE_PROBE=${probe}-probe;QT_SCALE_FACTOR=1.65;GUIDANCE_WINDOWED_EDIT=${mode}")
    endforeach()
  endforeach()
  add_test(NAME formula-dialog-small-screen COMMAND GuidanceProbes)
  set_tests_properties(formula-dialog-small-screen PROPERTIES
    WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}" TIMEOUT 120 LABELS "typography"
    ENVIRONMENT "${test_env};GUIDANCE_PROBE=formula-dialog-zoom-probe;QT_SCALE_FACTOR=2")
  # Fractional scrolling exposes the leading above the first selected glyph.
  # The probe covers both native and projected layout in the same run.
  foreach(scale IN ITEMS 1.5 1.75)
    add_test(NAME right-selection-${scale} COMMAND GuidanceProbes)
    set_tests_properties(right-selection-${scale} PROPERTIES
      WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}" TIMEOUT 120 LABELS "typography"
      ENVIRONMENT "${test_env};GUIDANCE_PROBE=right-selection-probe;QT_SCALE_FACTOR=${scale}")
  endforeach()
  add_test(NAME windowed-gesture-latency COMMAND GuidanceProbes)
  set_tests_properties(windowed-gesture-latency PROPERTIES
    WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}" TIMEOUT 120 LABELS "windowed"
    ENVIRONMENT "${test_env};GUIDANCE_PROBE=interaction-latency-probe;GUIDANCE_LATENCY_GESTURES=1;GUIDANCE_WINDOWED_EDIT=1")
  foreach(scale IN ITEMS 1.25 1.375 1.5 1.75 2)
    add_test(NAME windowed-damage-${scale} COMMAND GuidanceProbes)
    set_tests_properties(windowed-damage-${scale} PROPERTIES
      WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}" TIMEOUT 120 LABELS "windowed"
      ENVIRONMENT "${test_env};GUIDANCE_PROBE=viewport-damage-probe;QT_SCALE_FACTOR=${scale};GUIDANCE_WINDOWED_EDIT=1")
    add_test(NAME windowed-dpi-${scale} COMMAND GuidanceProbes)
    set_tests_properties(windowed-dpi-${scale} PROPERTIES
      WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}" TIMEOUT 240 LABELS "windowed"
      ENVIRONMENT "${test_env};GUIDANCE_PROBE=long-document-probe;QT_SCALE_FACTOR=${scale};GUIDANCE_TEST_DPR=${scale}")
    add_test(NAME windowed-complex-dpi-${scale} COMMAND GuidanceProbes)
    set_tests_properties(windowed-complex-dpi-${scale} PROPERTIES
      WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}" TIMEOUT 240 LABELS "windowed"
      ENVIRONMENT "${test_env};GUIDANCE_PROBE=complex-viewpoint-probe;QT_SCALE_FACTOR=${scale};GUIDANCE_TEST_DPR=${scale}")
    foreach(probe IN ITEMS long-table-drag table-spacing)
      add_test(NAME windowed-${probe}-${scale} COMMAND GuidanceProbes
               -platform offscreen:configfile=large-screen.json)
      set_tests_properties(windowed-${probe}-${scale} PROPERTIES
        WORKING_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}" TIMEOUT 120 LABELS "windowed"
        ENVIRONMENT "${test_env};GUIDANCE_PROBE=${probe}-probe;QT_SCALE_FACTOR=${scale};GUIDANCE_TEST_DPR=${scale};GUIDANCE_WINDOWED_EDIT=1")
    endforeach()
  endforeach()
  foreach(scale IN ITEMS 1 1.25 1.375 1.5 1.75 2)
    foreach(mode IN ITEMS 0 1)
      set(name underline-dpi-${scale}-${mode})
      add_test(NAME ${name} COMMAND GuidanceProbes)
      set_tests_properties(${name} PROPERTIES
        WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}" TIMEOUT 120 LABELS "typography"
        ENVIRONMENT "${test_env};GUIDANCE_PROBE=link-underline-probe;QT_SCALE_FACTOR=${scale};GUIDANCE_WINDOWED_EDIT=${mode}")
    endforeach()
  endforeach()
  # Replay disjoint and adjacent formatting edits before saving or switching views.
  function(add_format_replay seed scale)
    set(name format-switch-${seed})
    add_test(NAME ${name} COMMAND GuidanceProbes)
    set_tests_properties(${name} PROPERTIES
      WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}" TIMEOUT 240
      ENVIRONMENT "${test_env};GUIDANCE_PROBE=random-interaction-probe;GUIDANCE_SEED=${seed};GUIDANCE_STEPS=150;QT_SCALE_FACTOR=${scale}")
  endfunction()
  add_format_replay(1426875886 1.25)
  add_format_replay(1426875889 2)
  add_format_replay(1426875890 1)
  set_tests_properties(corpus-render-probe PROPERTIES FIXTURES_REQUIRED corpus)
  if(WIN32)
    # Exercise native font shaping (notably the Times New Roman "A " pair).
    # The probe keeps its editor hidden and does not access the clipboard.
    add_test(NAME mixed-prose-windows COMMAND GuidanceProbes -platform windows)
    set_tests_properties(mixed-prose-windows PROPERTIES
      ENVIRONMENT "${test_env};GUIDANCE_PROBE=mixed-prose-probe")
  endif()
  foreach(scale IN ITEMS 1.25 1.5 1.75 2)
    add_test(NAME code-shading-${scale} COMMAND GuidanceProbes)
    set_tests_properties(code-shading-${scale} PROPERTIES
      WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}" TIMEOUT 240 LABELS "code-shading"
      ENVIRONMENT "${test_env};GUIDANCE_PROBE=code-layout-probe;QT_SCALE_FACTOR=${scale}")
    add_test(NAME mixed-prose-${scale} COMMAND GuidanceProbes ${scale})
    set_tests_properties(mixed-prose-${scale} PROPERTIES
      ENVIRONMENT "${test_env};GUIDANCE_PROBE=mixed-prose-probe")
    add_test(NAME image-sampling-${scale} COMMAND GuidanceProbes ${scale})
    set_tests_properties(image-sampling-${scale} PROPERTIES
      ENVIRONMENT "${test_env};GUIDANCE_PROBE=image-sampling-probe")
  endforeach()
endif()

include(cmake/Packaging.cmake)
