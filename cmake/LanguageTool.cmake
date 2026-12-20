cmake_minimum_required(VERSION 3.17)
if(NOT DEST)
  message(FATAL_ERROR "Missing staging directory for LanguageTool")
endif()
file(MAKE_DIRECTORY "${DEST}")
function(unpack archive url sha)
  file(DOWNLOAD "${url}" "${DEST}/${archive}" EXPECTED_HASH "SHA256=${sha}"
       TLS_VERIFY ON SHOW_PROGRESS)
  execute_process(COMMAND "${CMAKE_COMMAND}" -E tar xf "${archive}"
                  WORKING_DIRECTORY "${DEST}" RESULT_VARIABLE status)
  if(NOT status EQUAL 0)
    message(FATAL_ERROR "Could not extract ${archive}")
  endif()
endfunction()

unpack(LanguageTool-6.6.zip "https://languagetool.org/download/LanguageTool-6.6.zip"
       53600506b399bb5ffe1e4c8dec794fd378212f14aaf38ccef9b6f89314d11631)
unpack(jre17.zip "https://github.com/adoptium/temurin17-binaries/releases/download/jdk-17.0.21.1%2B2/OpenJDK17U-jre_x64_windows_hotspot_17.0.21.1_2.zip"
       739d8f2fd286dc2736d55cc8c9260980baefd275ad48cda242335bb0f08e0795)

set(src "${DEST}/LanguageTool-6.6")
set(out "${DEST}/LanguageTool")
file(COPY "${src}/languagetool-commandline.jar" "${src}/COPYING.txt" "${src}/third-party-licenses"
     DESTINATION "${out}")
file(COPY "${DEST}/jdk-17.0.21.1+2-jre/" DESTINATION "${out}/runtime")
file(COPY "${src}/libs" DESTINATION "${out}"
     REGEX "/(asturian|catalan|dutch|french|german|portuguese|spanish)-pos-dict\\.jar$" EXCLUDE
     REGEX "/(languagetool-ga-dicts|morfologik-(ukrainian|crh)-lt)\\.jar$" EXCLUDE)
file(COPY "${src}/org" DESTINATION "${out}"
     REGEX "/(resource|rules)/[^/]+(/|$)" EXCLUDE)
foreach(lang IN ITEMS zh en ja)
  foreach(kind IN ITEMS resource rules)
    if(IS_DIRECTORY "${src}/org/languagetool/${kind}/${lang}")
      file(COPY "${src}/org/languagetool/${kind}/${lang}" DESTINATION "${out}/org/languagetool/${kind}")
    endif()
  endforeach()
endforeach()
# The CLI discovers its languages from this registry, not the directory names.
set(registry "META-INF/org/languagetool/language-module.properties")
file(STRINGS "${src}/${registry}" languages REGEX "^languageClasses=org\\.languagetool\\.language\\.(Chinese|English|Japanese)(,|$)")
list(REMOVE_DUPLICATES languages)
list(LENGTH languages count)
if(NOT count EQUAL 3 OR NOT EXISTS "${out}/runtime/bin/java.exe")
  message(FATAL_ERROR "Incomplete LanguageTool runtime")
endif()
list(JOIN languages "\n" enabled)
file(WRITE "${out}/${registry}" "${enabled}\n")
file(TOUCH "${DEST}/ready")
