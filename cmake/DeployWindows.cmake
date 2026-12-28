cmake_minimum_required(VERSION 3.17)

# windeployqt handles Qt and its plugins. Follow the remaining imports,
# including ICU data and the compression libraries used by libarchive.
get_filename_component(output "${APP}" DIRECTORY)
set(search_dirs)
foreach(dir IN ITEMS "${ICU_DIR}" "${ARCHIVE_DIR}" "${ZLIB_DIR}" "${MD4C_DIR}")
  get_filename_component(prefix "${dir}" DIRECTORY)
  list(APPEND search_dirs "${dir}" "${prefix}/bin64" "${prefix}/bin")
endforeach()
file(TO_CMAKE_PATH "$ENV{PATH}" path_dirs)
file(GET_RUNTIME_DEPENDENCIES
  EXECUTABLES "${APP}"
  DIRECTORIES ${search_dirs} "${TOOLCHAIN_DIR}" ${path_dirs}
  PRE_EXCLUDE_REGEXES "^(api-ms-|ext-ms-|qt6)"
  POST_EXCLUDE_REGEXES "[Ss][Yy][Ss][Tt][Ee][Mm]32[/\\\\]"
  RESOLVED_DEPENDENCIES_VAR libraries)
foreach(dll IN LISTS libraries)
  get_filename_component(dir "${dll}" DIRECTORY)
  if(NOT dir STREQUAL output)
    file(INSTALL "${dll}" DESTINATION "${output}" TYPE FILE)
  endif()
endforeach()
