if(WIN32)
  option(GUIDANCE_BUNDLE_LANGUAGETOOL "Bundle offline Chinese, English and Japanese checking (Windows x64)" ON)
  if(GUIDANCE_BUNDLE_LANGUAGETOOL)
    set(lt_dir "${CMAKE_CURRENT_BINARY_DIR}/grammar-runtime")
    add_custom_command(OUTPUT "${lt_dir}/ready"
      COMMAND "${CMAKE_COMMAND}" "-DDEST=${lt_dir}" -P "${CMAKE_CURRENT_LIST_DIR}/LanguageTool.cmake"
      DEPENDS "${CMAKE_CURRENT_LIST_DIR}/LanguageTool.cmake" VERBATIM)
    add_custom_target(GrammarRuntime DEPENDS "${lt_dir}/ready")
    add_dependencies(Guidance GrammarRuntime)
    install(DIRECTORY "${lt_dir}/LanguageTool" DESTINATION . COMPONENT Runtime)
  endif()
  set(license_dir licenses)
  install(TARGETS Guidance RUNTIME DESTINATION . COMPONENT Runtime)
  install(DIRECTORY "${GUIDANCE_LANGUAGE_DATA_DIR}/" DESTINATION "data" COMPONENT Runtime)
elseif(CMAKE_SYSTEM_NAME STREQUAL "Linux")
  include(GNUInstallDirs)
  set(license_dir "${CMAKE_INSTALL_DATADIR}/licenses/guidance")
  install(TARGETS Guidance RUNTIME DESTINATION "${CMAKE_INSTALL_BINDIR}" COMPONENT Runtime)
  install(FILES packaging/linux/Guidance.desktop
          DESTINATION "${CMAKE_INSTALL_DATADIR}/applications" COMPONENT Runtime)
  install(FILES packaging/linux/guidance-mime.xml
          DESTINATION "${CMAKE_INSTALL_DATADIR}/mime/packages" COMPONENT Runtime)
  install(FILES resources/icons/breeze/kwrite.svg
          DESTINATION "${CMAKE_INSTALL_DATADIR}/icons/hicolor/scalable/apps"
          RENAME Guidance.svg COMPONENT Runtime)
  install(DIRECTORY "${GUIDANCE_LANGUAGE_DATA_DIR}/" DESTINATION "${CMAKE_INSTALL_DATADIR}/guidance"
          COMPONENT Runtime)
else()
  return()
endif()

foreach(notice IN ITEMS LICENSE third_party/mathjax/LICENSE third_party/prismjs/LICENSE
        third_party/readings/NOTICE third_party/readings/LICENSE-pinyin third_party/readings/LICENSE-unicode
        third_party/readings/LICENSE-ja-zh third_party/readings/LICENSE-zh-ja-dict.txt
        third_party/readings/LICENSE-jitendex-zh.txt third_party/readings/NOTICE-jitendex-zh.md
        third_party/readings/LICENSE-ecdict.txt third_party/readings/LICENSE-unidic
        third_party/readings/LICENSE-openjtalk
        third_party/qmarkdowntextedit/LICENSE third_party/qmarkdowntextedit/media/NOTICE
        resources/icons/breeze/COPYING-ICONS resources/icons/oxygen/COPYING)
  get_filename_component(subdir "${notice}" DIRECTORY)
  install(FILES "${notice}" DESTINATION "${license_dir}/${subdir}" COMPONENT Runtime)
endforeach()

if(WIN32)
  if(MSVC AND CMAKE_SIZEOF_VOID_P EQUAL 8)
    set(CMAKE_INSTALL_SYSTEM_RUNTIME_LIBS_SKIP TRUE)
    include(InstallRequiredSystemLibraries)
    install(FILES ${CMAKE_INSTALL_SYSTEM_RUNTIME_LIBS} DESTINATION . COMPONENT Runtime)
    set(GUIDANCE_ISCC "" CACHE FILEPATH "Path to the Inno Setup command-line compiler")
    add_custom_target(windows-installer
      COMMAND "${CMAKE_COMMAND}" "-DBUILD=${CMAKE_BINARY_DIR}" "-DSOURCE=${CMAKE_SOURCE_DIR}"
              "-DVERSION=${PROJECT_VERSION}" "-DCONFIG=$<CONFIG>"
              "-DDEPLOY=$<TARGET_FILE:Qt6::windeployqt>" "-DISCC=${GUIDANCE_ISCC}"
              "-DICU_DIR=$<TARGET_FILE_DIR:ICU::uc>"
              "-DARCHIVE_DIR=$<TARGET_FILE_DIR:LibArchive::LibArchive>"
              "-DMD4C_DIR=$<TARGET_FILE_DIR:${guidance_md4c_target}>"
              "-DZLIB_DIR=$<TARGET_FILE_DIR:ZLIB::ZLIB>"
              -P "${CMAKE_CURRENT_LIST_DIR}/WindowsInstaller.cmake"
      DEPENDS Guidance VERBATIM USES_TERMINAL)
  endif()
  return()
endif()

set(CPACK_PACKAGE_NAME guidance)
set(CPACK_PACKAGE_VERSION "${GUIDANCE_VERSION}")
set(CPACK_PACKAGE_VENDOR "Guidance contributors")
set(CPACK_PACKAGE_CONTACT "Guidance contributors <serial2007@users.noreply.github.com>")
set(CPACK_PACKAGE_HOMEPAGE_URL "https://github.com/serial2007/Guidance")
set(CPACK_PACKAGE_DESCRIPTION_SUMMARY "Offline Markdown notebook, dictionary and diary")
set(CPACK_PACKAGING_INSTALL_PREFIX "/usr")
set(CPACK_GENERATOR "DEB;RPM")
set(CPACK_DEBIAN_FILE_NAME DEB-DEFAULT)
set(CPACK_DEBIAN_PACKAGE_SECTION editors)
set(CPACK_DEBIAN_PACKAGE_SHLIBDEPS ON)
set(CPACK_DEBIAN_PACKAGE_SUGGESTS "languagetool")
set(CPACK_DEBIAN_PACKAGE_DEPENDS "qt6-qpa-plugins, qt6-image-formats-plugins, libqt6svg6, shared-mime-info, desktop-file-utils, xdg-utils")
set(CPACK_RPM_FILE_NAME RPM-DEFAULT)
set(CPACK_RPM_PACKAGE_SUGGESTS "languagetool")
set(CPACK_RPM_PACKAGE_LICENSE "MIT AND Apache-2.0 AND LGPL-3.0-or-later")
set(CPACK_RPM_PACKAGE_REQUIRES "qt6-qtbase-gui, qt6-qtsvg, shared-mime-info, desktop-file-utils, xdg-utils")
set(CPACK_RPM_EXCLUDE_FROM_AUTO_FILELIST_ADDITION
    /usr/share/applications /usr/share/mime /usr/share/mime/packages /usr/share/icons /usr/share/icons/hicolor
    /usr/share/icons/hicolor/scalable /usr/share/icons/hicolor/scalable/apps /usr/share/licenses)
include(CPack)
