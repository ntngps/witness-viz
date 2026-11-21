#pragma once

#define TO_STRING2(s) L#s
#define TO_STRING(s) TO_STRING2(s)

// If you change the version or name, also update the matching strings in App.rc
// and <TargetName> in App.vcxproj (EXE_NAME must match the built exe's filename).
#define MAJOR 26
#define MINOR 10
#define PATCH 20

#define VERSION_STR     TO_STRING(MAJOR) L"." TO_STRING(MINOR) L"." TO_STRING(PATCH)
#define VERSION         MAJOR, MINOR, PATCH

#define PRODUCT_NAME L"Witness Visualizer"
#define WINDOW_CLASS L"WitnessVisualizer"
#define WINDOW_TITLE PRODUCT_NAME L" v" VERSION_STR
#define EXE_NAME	 L"WitnessVisualizer.exe"
