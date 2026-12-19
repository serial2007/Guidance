cmake_minimum_required(VERSION 3.17)
project(Guidance LANGUAGES CXX)
find_package(Qt6 6.5 REQUIRED COMPONENTS Widgets Svg PrintSupport Network Qml Xml)
find_package(ZLIB REQUIRED)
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
# https://github.com/pbek/qmarkdowntextedit @ 1cf4547b33ab3dbb29f4cf76a3a0ecbf3f8e2a98 (MIT)
set(md third_party/qmarkdowntextedit)
add_library(GuidanceSupport OBJECT resources.qrc cli.cpp notebookcli.cpp entryarchive.cpp epub.cpp mdstore.cpp imagefiles.cpp sourceformat.cpp searchpattern.cpp codescroll.cpp codesyntax.cpp
    ${md}/qmarkdowntextedit.cpp
    ${md}/markdownhighlighter.cpp
    ${md}/qownlanguagedata.cpp
    ${md}/linenumberarea.h
    ${md}/qplaintexteditsearchwidget.cpp
    ${md}/qplaintexteditsearchwidget.ui
    ${md}/media.qrc)
set_target_properties(GuidanceSupport PROPERTIES AUTOMOC ON AUTOUIC ON AUTORCC ON)
target_include_directories(GuidanceSupport PUBLIC ${md} ${CMAKE_CURRENT_SOURCE_DIR})
target_link_libraries(GuidanceSupport PUBLIC Qt6::Widgets Qt6::Svg Qt6::PrintSupport Qt6::Network Qt6::Qml Qt6::Xml ICU::i18n ICU::uc Threads::Threads LibArchive::LibArchive ZLIB::ZLIB)
if(WIN32)
  target_link_libraries(GuidanceSupport PUBLIC shell32 shlwapi)
elseif(CMAKE_SYSTEM_NAME STREQUAL "Linux")
  find_package(Qt6 6.5 REQUIRED COMPONENTS DBus)
  target_link_libraries(GuidanceSupport PUBLIC Qt6::DBus)
endif()
target_compile_features(GuidanceSupport PUBLIC cxx_std_17)
add_executable(Guidance main.cpp)
target_link_libraries(Guidance PRIVATE GuidanceSupport)
if(WIN32)
  enable_language(RC)
  target_sources(Guidance PRIVATE resources/guidance.rc)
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
              "-DZLIB_DIR=$<TARGET_FILE_DIR:ZLIB::ZLIB>"
              "-DTOOLCHAIN_DIR=${compiler_dir}"
              -P "${CMAKE_CURRENT_SOURCE_DIR}/cmake/DeployWindows.cmake"
      VERBATIM)
  endif()
endif()

option(GUIDANCE_BUILD_TESTS "Build editor regression tests" OFF)
if(GUIDANCE_BUILD_TESTS)
  enable_testing()
  find_package(Qt6 REQUIRED COMPONENTS Test)
  find_package(Python3 REQUIRED COMPONENTS Interpreter)
  add_test(NAME cli COMMAND "${Python3_EXECUTABLE}" "${CMAKE_CURRENT_SOURCE_DIR}/tests/cli.py"
           "$<TARGET_FILE:Guidance>")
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
  foreach(src IN LISTS probes)
    get_filename_component(name "${src}" NAME_WE)
    add_executable(${name} "${src}")
    target_link_libraries(${name} PRIVATE GuidanceSupport Qt6::Test)
    target_compile_definitions(${name} PRIVATE GUIDANCE_TEST)
    if(CMAKE_CXX_COMPILER_ID MATCHES "GNU|Clang" AND NOT MSVC)
      target_compile_options(${name} PRIVATE -O0 -g0)
    endif()
    set_target_properties(${name} PROPERTIES RUNTIME_OUTPUT_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}/tests")
    add_test(NAME ${name} COMMAND ${name})
    set_tests_properties(${name} PROPERTIES
      WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}" TIMEOUT 240
      ENVIRONMENT "QT_QPA_PLATFORM=offscreen;TMPDIR=${test_tmp};TEMP=${test_tmp};TMP=${test_tmp};GUIDANCE_CORPUS_DIR=${test_tmp}/corpus")
  endforeach()
  set_tests_properties(corpus-render-probe PROPERTIES FIXTURES_REQUIRED corpus)
  foreach(scale IN ITEMS 1.25 1.5 1.75 2)
    add_test(NAME image-sampling-${scale} COMMAND image-sampling-probe ${scale})
    set_tests_properties(image-sampling-${scale} PROPERTIES
      ENVIRONMENT "QT_QPA_PLATFORM=offscreen;TMPDIR=${test_tmp};TEMP=${test_tmp};TMP=${test_tmp}")
  endforeach()
endif()
