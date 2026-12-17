cmake_minimum_required(VERSION 3.16)
project(Guidance LANGUAGES CXX)
find_package(Qt6 REQUIRED COMPONENTS Widgets Svg PrintSupport Network Qml GuiPrivate)
find_package(ICU REQUIRED COMPONENTS i18n uc)
# https://github.com/pbek/qmarkdowntextedit @ 1cf4547b33ab3dbb29f4cf76a3a0ecbf3f8e2a98 (MIT)
set(md third_party/qmarkdowntextedit)
add_executable(Guidance main.cpp resources.qrc
    ${md}/qmarkdowntextedit.cpp
    ${md}/markdownhighlighter.cpp
    ${md}/qownlanguagedata.cpp
    ${md}/linenumberarea.h
    ${md}/qplaintexteditsearchwidget.cpp
    ${md}/qplaintexteditsearchwidget.ui
    ${md}/media.qrc)
set_target_properties(Guidance PROPERTIES AUTOMOC ON AUTOUIC ON AUTORCC ON)
target_include_directories(Guidance PRIVATE ${md})
target_link_libraries(Guidance PRIVATE Qt6::Widgets Qt6::Svg Qt6::PrintSupport Qt6::Network Qt6::Qml Qt6::GuiPrivate ICU::i18n ICU::uc)
target_compile_features(Guidance PRIVATE cxx_std_17)
option(GUIDANCE_WINDOWS_CONSOLE "Keep a console window on Windows" OFF)
if(WIN32 AND NOT GUIDANCE_WINDOWS_CONSOLE)
  set_target_properties(Guidance PROPERTIES WIN32_EXECUTABLE TRUE)
  if(TARGET Qt6::EntryPoint)
    target_link_libraries(Guidance PRIVATE Qt6::EntryPoint)
  endif()
endif()
