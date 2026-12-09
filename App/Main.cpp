#include "pch.h"
#include "Richedit.h"
#include "Version.h"
#include "shellapi.h"
#include "Shlobj.h"
#include <commdlg.h> // Save/Load Path file dialogs

#include "Trainer.h"
#include "Hotkeys.h"

#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <fstream>
#include <mutex>
#include <unordered_set>

#define HEARTBEAT           0x401
#define SAVE_POS            0x402
#define LOAD_POS            0x403
#define NOCLIP_SPEED        0x404
#define SPRINT_SPEED        0x405
#define FOV_CURRENT         0x406
#define NOCLIP_ENABLED      0x407
#define CAN_SAVE            0x408
#define DOORS_PRACTICE      0x409
#define INFINITE_CHALLENGE  0x410
#define OPEN_CONSOLE        0x411
#define ACTIVATE_GAME       0x412
#define OPEN_SAVES          0x413
#define SHOW_PANELS         0x414
#define SHOW_NEARBY         0x415
#define EXPORT              0x416
#define START_TIMER         0x417
#define SNAP_TO_PANEL       0x419
#define DISTANCE_GATING     0x420
#define EP_OVERLAY          0x421
#define CLAMP_AIM           0x422
#define OPEN_DOOR           0x423
#define NOCLIP_UP           0x424
#define NOCLIP_DOWN         0x425
#define KEY_RELEASED        0x426
#define OPEN_KEYBINDS       0x427
#define NOCLIP_SMOOTHING    0x430
#define KEYFRAME_ADD        0x431
#define KEYFRAME_REMOVE     0x432
#define KEYFRAME_PREV       0x433
#define KEYFRAME_NEXT       0x434
#define KEYFRAME_REMOVE_SEL 0x435
#define EASING_SPEED        0x436
#define KEYFRAME_LIST       0x437
#define DOLLY_MARK          0x438
#define DOLLY_START         0x439
#define DOLLY_BACK          0x43A
#define DOLLY_END_FOV       0x43B
#define DOLLY_SECONDS       0x43C
#define KEYFRAME_REFRESH    (WM_APP + 1)
#define DOLLY_STATUS        (WM_APP + 2)
#define DOLLY_DONE          (WM_APP + 3)
#define MOVE_DONE           (WM_APP + 4)
#define PATH_PLAY           0x43D
#define PATH_CURVED         0x43E
#define PATH_SECONDS        0x43F
#define PATH_SAVE           0x440
#define PATH_LOAD           0x441
#define ORBIT_START         0x442
#define ORBIT_SPEED         0x443
#define ORBIT_STATUS        (WM_APP + 5)
#define LOOK_AT_LOCK        0x444

// BUGS:
// - Changing from old ver to new ver can set FOV = 0?

// Feature requests:
// - Bug report can submit via google forms? Maybe also a 'help/about' which has a button for generic feedback?
// - show solve collision
//   The trick here is going to be immediate-mode UI, coupled with determining which entities are presenting collision.
// - show player collision
// - Icon for trainer
//   https://stackoverflow.com/questions/40933304
// - Save settings to some file, and reload them on trainer start
// - CreateRemoteThread + VirtualAllocEx allows me to *run* code in another process. This seems... powerful!
// - SuspendThread as a way to pause the game when an assert fires? Then I could investigate...
// - Change the solution fade time so that you can TP to puzzle (or whatever) and see what you traced. This will be easier than GDI+ nonsense.
//   It's still hard though.

// Bad/Hard ideas:
// - Basic timer, Show time of last challenge / last 20 challenges
//   Out of scope.
// - Avoid hanging the UI during load; call Trainer::ctor on a background thread.
//   Instead, I just sped up the sigscan.
// - Show currently traced line (hard, requires changes in Memory)
//   Would also require figuring out what needs to be changed to properly reset "panel data".
//   I actually figured out how to do this, but drawing the line is a behemoth.
// - _timing asl to the trainer? Just something simple would be good enough, mostly
// - LOD hack
// - Change current save name
//   Not possible -- the name of the save is created dynamically from the save file

// Globals
HWND g_hwnd;
HINSTANCE g_hInstance;
std::shared_ptr<Trainer> g_trainer;
std::shared_ptr<Memory> g_witnessProc;
HWND g_noclipSpeed, g_currentPos, g_savedPos, g_fovCurrent, g_sprintSpeed, g_activePanel, g_panelDist, g_panelName, g_panelState, g_panelPicture, g_activateGame, g_snapToPanel, g_snapToLabel, g_canSave, g_videoData, g_flyUp, g_flyDown;

std::vector<float> g_savedCameraPos = {0.0f, 0.0f, 0.0f};
std::vector<float> g_savedCameraAng = {0.0f, 0.0f};

struct Keyframe {
    std::vector<float> pos;
    std::vector<float> ang;
    float fov = 0.0f; // horizontal FOV in degrees, as in the FOV field; 0 = not recorded (failed read)
};
std::vector<Keyframe> g_keyframes;
int g_currentKeyframeIdx = -1;
int g_targetKeyframeIdx = -1;     // >= 0 while a glide or path is running; set to -1 to cancel it
int g_glideGeneration = 0;        // bumped by every new glide or path, so an older one knows to stop
int g_pathGeneration = 0;         // generation of the last Play Path, so pressing it again can stop it
std::mutex g_keyframeMutex;       // guards the keyframe values above
HWND g_keyframeList = nullptr;
HWND g_easingSpeed = nullptr;
HWND g_pathSeconds = nullptr;
// While a glide or path writes the FOV, the heartbeat FOV sync only reads it. MOVE_DONE (UI thread)
// puts the final FOV into the FOV field *before* clearing this, the same order as DOLLY_DONE.
std::atomic<bool> g_moveOwnsFov = false;
std::atomic<float> g_moveLastFov = 0.0f;

// --- DOLLY ZOOM ---
// The camera slides along its view direction while the FOV changes so that
// (distance to subject) * tan(FOV / 2) stays constant: the subject's depth plane holds still
// on screen while the background stretches or squashes around it.
std::mutex g_dollyMutex;                 // guards the three values below
std::vector<float> g_dollySubject;       // empty until the user marks a subject
float g_dollyReturnFov = 0.0f;           // FOV the last forward dolly started at (for "Dolly Back")
std::wstring g_dollyStatusText;          // shown in g_dollyStatus by the UI thread (DOLLY_STATUS)
std::atomic<bool> g_dollyRunning = false; // cleared on the UI thread by DOLLY_DONE, see there
std::atomic<bool> g_dollyCancel = false;

// --- ORBIT ---
// Circles the camera around the dolly's marked subject, always facing it. Runs until stopped.
std::atomic<bool> g_orbitRunning = false;       // set by StartOrbit, cleared by the orbit thread as it exits
std::atomic<bool> g_orbitStopRequested = false; // ease to a gentle stop (Orbit pressed again)
std::atomic<bool> g_orbitCancel = false;        // stop right now (another camera move started, noclip off, game closed)
std::wstring g_orbitStatusText;                 // guarded by g_dollyMutex, shown by the UI thread (ORBIT_STATUS)
HWND g_orbitSpeed = nullptr, g_orbitStatus = nullptr;

// --- LOOK-AT LOCK ---
// While on, keeps the camera aimed at the dolly's marked subject wherever it moves (drone, noclip WASD).
std::atomic<bool> g_lookAtOn = false;            // mirrors the Look-at Lock checkbox (the thread can't cheaply read it)
std::atomic<bool> g_lookAtThreadRunning = false; // set by SetLookAtLock, cleared by the thread as it exits

// --- DRONE ENGINE ---
// Runs on its own ~500 Hz thread (DroneThread). The heartbeat copies the controls it needs into these.
std::atomic<bool>  g_droneOn = false;             // Cinematic Z-Smoothing is ticked and the game is running
std::atomic<float> g_droneSpeed = 10.0f;          // the Noclip Speed field
std::atomic<bool>  g_droneThreadRunning = false;  // set by the heartbeat when it starts the thread, cleared as it exits
std::atomic<float> g_dollyLastFov = 0.0f; // last FOV the dolly wrote, copied into the FOV field when it ends
HWND g_dollyEndFov = nullptr, g_dollySeconds = nullptr, g_dollyStatus = nullptr;

int previousPanel = -1;
std::vector<float> previousPanelStart;

#define SetWindowTextA(...) static_assert(false, "Call SetStringText instead of SetWindowTextA");
#define SetWindowTextW(...) static_assert(false, "Call SetStringText instead of SetWindowTextW");
#undef SetWindowText
#define SetWindowText(...) static_assert(false, "Call SetStringText instead of SetWindowText");

void SetStringText(HWND hwnd, const std::string& text) {
    static std::unordered_map<HWND, std::string> hwndText;
    auto search = hwndText.find(hwnd);
    if (search != hwndText.end()) {
        if (search->second == text) return;
        search->second = text;
    } else {
        hwndText[hwnd] = text;
    }

#pragma push_macro("SetWindowTextA")
#undef SetWindowTextA
    SetWindowTextA(hwnd, text.c_str());
#pragma pop_macro("SetWindowTextA")
}

void SetStringText(HWND hwnd, const std::wstring& text) {
    static std::unordered_map<HWND, std::wstring> hwndText;
    auto search = hwndText.find(hwnd);
    if (search != hwndText.end()) {
        if (search->second == text) return;
        search->second = text;
    } else {
        hwndText[hwnd] = text;
    }

#pragma push_macro("SetWindowTextW")
#undef SetWindowTextW
    SetWindowTextW(hwnd, text.c_str());
#pragma pop_macro("SetWindowTextW")
}

void SetPosAndAngText(HWND hwnd, const std::vector<float>& pos, const std::vector<float>& ang) {
    assert(pos.size() == 3, "[Internal error] Attempted to set position of <> 3 elements");
    assert(ang.size() == 2, "[Internal error] Attempted to set angle of <> 2 elements");
    std::wstring text(128, '\0');
    swprintf_s(text.data(), text.size(), L"X %.3f\nY %.3f\nZ %.3f\n\u0398 %.8f\n\u03A6 %.8f", pos[0], pos[1], pos[2], ang[0], ang[1]);
    SetStringText(hwnd, text);
}

void SetFloatText(HWND hwnd, float f) {
    std::wstring text(15, '\0');
    int size = swprintf_s(text.data(), text.size() + 1, L"%.8g", f);
    text.resize(size);
    SetStringText(hwnd, text);
}

std::wstring GetWindowString(HWND hwnd) {
    SetLastError(0); // GetWindowTextLength does not clear LastError.
    int length = GetWindowTextLengthW(hwnd);
    std::wstring text(length, L'\0');
    length = GetWindowTextW(hwnd, text.data(), static_cast<int>(text.size() + 1)); // Length includes the null terminator
    text.resize(length);
    return text;
}

float GetWindowFloat(HWND hwnd) {
    return wcstof(GetWindowString(hwnd).c_str(), nullptr);
}

void RefreshKeyframeList() {
    // Hold the lock across the reset AND repopulation so a command thread can't
    // mutate g_keyframes between the two.
    std::lock_guard<std::mutex> lock(g_keyframeMutex);
    SendMessage(g_keyframeList, LB_RESETCONTENT, 0, 0);
    for (int i = 0; i < (int)g_keyframes.size(); i++) {
        const auto& kf = g_keyframes[i];
        std::wstring entry(80, L'\0');
        int len = kf.fov > 0.0f
            // Single spaces so an entry with the FOV still fits beside the scrollbar.
            ? swprintf_s(entry.data(), entry.size(), L"[%d] X%.1f Y%.1f Z%.1f %.0f\x00B0", i + 1, kf.pos[0], kf.pos[1], kf.pos[2], kf.fov)
            : swprintf_s(entry.data(), entry.size(), L"[%d] X%.1f Y%.1f Z%.1f", i + 1, kf.pos[0], kf.pos[1], kf.pos[2]);
        entry.resize(len > 0 ? len : 0);
        SendMessage(g_keyframeList, LB_ADDSTRING, 0, (LPARAM)entry.c_str());
    }
    if (g_currentKeyframeIdx >= 0 && g_currentKeyframeIdx < (int)g_keyframes.size()) {
        SendMessage(g_keyframeList, LB_SETCURSEL, g_currentKeyframeIdx, 0);
    }
}

void SetVideoData(const Trainer::VideoData& videoData) {
#if _DEBUG
    std::string text(1024, '\0');
    sprintf_s(text.data(), text.size(), "Next sound index: %d\nMax sound index: %d\nDry sound ID: 0x%05X (index: %d)\nVideo: %s\nFrame: %05d / %05d\n",
        videoData.nextUnusedIdIdx,
        videoData.numUnusedIds,
        videoData.videoDrySoundId,
        videoData.videoDrySoundIdIdx,
        videoData.fileName.c_str(),
        videoData.currentFrame,
        videoData.totalFrames);
    SetStringText(g_videoData, text);
#endif
}

// We can do 3 different things in this function:
// activePanel != -1, previousPanel != activePanel -> Started solving a panel, show information about it
// activePanel != -1, previousPanel == activePanel -> Actively solving a panel, show information about it
// activePanel == -1, previousPanel != -1 -> Stopped solving a panel, show information about the previous panel.
void SetActivePanel(int activePanel) {
    if (activePanel != -1) previousPanel = activePanel;

    std::string typeName = "entity";

    if (g_trainer) {
        std::shared_ptr<Trainer::EntityData> entityData = g_trainer->GetEntityData(previousPanel);
        if (!entityData) {
            SetStringText(g_panelName, "");
            SetStringText(g_panelState, "");
            SetStringText(g_panelDist, "");
            CheckDlgButton(g_hwnd, SNAP_TO_PANEL, false);
            EnableWindow(g_snapToLabel, false);
            EnableWindow(g_snapToPanel, false);
        } else {
            typeName = entityData->type;
            SetStringText(g_panelName, "Name: " + entityData->name);
            SetStringText(g_panelState, entityData->state);
            if (!entityData->startPoint.empty()) {
                previousPanelStart = entityData->startPoint;
            }
            if (!previousPanelStart.empty()) {
                auto cameraPos = g_trainer->GetCameraPos();
                auto distance = sqrt(pow(previousPanelStart[0] - cameraPos[0], 2) + pow(previousPanelStart[1] - cameraPos[1], 2) + pow(previousPanelStart[2] - cameraPos[2], 2));
                SetStringText(g_panelDist, "Distance to " + entityData->type + ": " + std::to_string(distance));
                SetStringText(g_snapToLabel, "Lock view to " + entityData->type);
                EnableWindow(g_snapToLabel, true);
                EnableWindow(g_snapToPanel, true);
            }
        }
    }

    std::stringstream ss;
    if (activePanel != -1) {
        ss << "Active " << typeName << ":";
    } else if (previousPanel != -1) {
        ss << "Previous " << typeName << ":";
    } else {
        ss << "No active entity";
    }
    if (previousPanel != -1) {
        ss << " 0x" << std::hex << std::setfill('0') << std::setw(5) << previousPanel;
    }
    SetStringText(g_activePanel, ss.str());
}

bool ToggleOptionAndReturnNewState(int message) {
    bool enabled = IsDlgButtonChecked(g_hwnd, message);
    CheckDlgButton(g_hwnd, message, !enabled);
    return !enabled;
}

void LaunchSteamGame(int gameId) {
    // Steam does not like launching games with arguments. Just accept it.
    std::string steamUrl = "steam://rungameid/" + std::to_string(gameId);
    ShellExecuteA(g_hwnd, "open", steamUrl.c_str(), NULL, NULL, SW_SHOWDEFAULT);
}

// --- DOLLY ZOOM ---
// These can be called from the UI thread (heartbeat hotkey poll) or a command thread (buttons),
// so they never touch controls directly: status text goes through DOLLY_STATUS to the UI thread.
void SetDollyStatus(const std::wstring& text) {
    {
        std::lock_guard<std::mutex> lock(g_dollyMutex);
        g_dollyStatusText = text;
    }
    PostMessage(g_hwnd, DOLLY_STATUS, 0, 0);
}

void MarkDollySubject(const std::shared_ptr<Trainer>& trainer) {
    if (!trainer) return;
    auto pos = trainer->GetCameraPos();
    {
        std::lock_guard<std::mutex> lock(g_dollyMutex);
        g_dollySubject = pos;
    }
    MessageBeep(MB_OK); // audible confirmation, since the game is usually fullscreen
    SetDollyStatus(L"Subject marked");
}

// goBack = false: dolly from the current FOV to the End FOV field.
// goBack = true:  dolly back to the FOV the last forward dolly started from.
// Pressing either while a dolly is running stops it where it is.
void StartDolly(const std::shared_ptr<Trainer>& trainer, bool goBack) {
    if (!trainer) return;
    if (g_dollyRunning.exchange(true)) {
        g_dollyCancel = true;
        return;
    }
    auto fail = [](const std::wstring& message) {
        g_dollyRunning = false;
        MessageBeep(MB_ICONHAND);
        SetDollyStatus(message);
    };

    if (!IsDlgButtonChecked(g_hwnd, NOCLIP_ENABLED)) return fail(L"Turn on noclip first");

    std::vector<float> subject;
    float targetFov = 0.0f;
    {
        std::lock_guard<std::mutex> lock(g_dollyMutex);
        subject = g_dollySubject;
        if (goBack) targetFov = g_dollyReturnFov;
    }
    if (subject.size() != 3) return fail(L"Mark a subject first (Ctrl+4)");
    if (goBack) {
        if (targetFov <= 0.0f) return fail(L"Nothing to go back to yet");
    } else {
        targetFov = GetWindowFloat(g_dollyEndFov);
        if (targetFov < 1.0f || targetFov > 170.0f) return fail(L"End FOV must be 1 to 170");
    }
    float seconds = GetWindowFloat(g_dollySeconds);
    if (seconds <= 0.0f) return fail(L"Seconds must be above 0");

    float startFov = trainer->GetFov();
    if (startFov <= 0.0f) return fail(L"Couldn't read the game's FOV");
    auto startPos = trainer->GetCameraPos();
    auto ang = trainer->GetCameraAng(); // [0] = yaw, [1] = pitch (radians), same as the drone engine

    // Forward (view) direction. The camera slides along this line and never turns.
    const double fwd[3] = {
        cos(ang[1]) * cos(ang[0]),
        cos(ang[1]) * sin(ang[0]),
        sin(ang[1]),
    };
    // Depth of the subject along the view direction. Everything at this depth holds still on screen.
    const double d0 = (subject[0] - startPos[0]) * fwd[0]
                    + (subject[1] - startPos[1]) * fwd[1]
                    + (subject[2] - startPos[2]) * fwd[2];
    if (d0 < 0.5) return fail(L"Subject is behind or too close");

    constexpr double kDegToRad = 3.14159265358979323846 / 180.0;
    const double k  = d0 * tan(startFov * 0.5 * kDegToRad); // half-width of the frame at the subject
    const double d1 = k / tan(targetFov * 0.5 * kDegToRad);  // subject depth once we reach targetFov

    if (!goBack) {
        std::lock_guard<std::mutex> lock(g_dollyMutex);
        g_dollyReturnFov = startFov;
    }
    {
        // A dolly and a keyframe glide would fight over the camera; the newest one wins.
        std::lock_guard<std::mutex> lock(g_keyframeMutex);
        g_targetKeyframeIdx = -1;
    }
    if (g_orbitRunning) g_orbitCancel = true; // same for an orbit
    g_dollyCancel = false;
    g_dollyLastFov = startFov;

    std::wstring status(64, L'\0');
    int len = swprintf_s(status.data(), status.size(), L"Dolly: %.1f to %.1f m away", d0, d1);
    status.resize(len > 0 ? len : 0);
    SetDollyStatus(status);

    std::thread([trainer, startPos, fwd0 = fwd[0], fwd1 = fwd[1], fwd2 = fwd[2], d0, d1, k, seconds, targetFov] {
        SetCurrentThreadName(L"Dolly Zoom");

        // The heartbeat only ticks 10x per second, which would make the zoom visibly step.
        // Instead this thread updates ~500x per second, timed against the real clock.
#ifndef CREATE_WAITABLE_TIMER_HIGH_RESOLUTION
#define CREATE_WAITABLE_TIMER_HIGH_RESOLUTION 0x00000002
#endif
        HANDLE timer = CreateWaitableTimerExW(NULL, NULL, CREATE_WAITABLE_TIMER_HIGH_RESOLUTION, TIMER_ALL_ACCESS);

        const auto t0 = std::chrono::steady_clock::now();
        bool finished = false;
        while (!g_dollyCancel && trainer->HeartbeatActive()) {
            {
                std::lock_guard<std::mutex> lock(g_keyframeMutex);
                if (g_targetKeyframeIdx >= 0) break; // a keyframe glide took over
            }

            double u = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() / seconds;
            if (u >= 1.0) { u = 1.0; finished = true; }
            double s = u * u * (3.0 - 2.0 * u); // smoothstep, same easing as the keyframes
            double d = d0 + s * (d1 - d0);
            double fov = finished ? targetFov : 2.0 * atan(k / d) / kDegToRad;

            double travel = d0 - d; // positive = moving toward the subject
            trainer->SetCameraPos({
                (float)(startPos[0] + fwd0 * travel),
                (float)(startPos[1] + fwd1 * travel),
                (float)(startPos[2] + fwd2 * travel),
            });
            trainer->SetFov(fov);
            g_dollyLastFov = (float)fov;

            if (finished) break;
            if (timer) {
                LARGE_INTEGER due;
                due.QuadPart = -20000; // 2 ms, in 100 ns units (negative = relative)
                SetWaitableTimer(timer, &due, 0, NULL, NULL, FALSE);
                WaitForSingleObject(timer, 10);
            } else {
                Sleep(1);
            }
        }
        if (timer) CloseHandle(timer);

        SetDollyStatus(finished ? L"Dolly done" : L"Dolly stopped");
        PostMessage(g_hwnd, DOLLY_DONE, 0, 0);
    }).detach();
}

// --- KEYFRAME GLIDES ---
// Glides the camera from where it is now to the previous (goNext = false) or next keyframe.
// Called from the UI thread (heartbeat hotkey poll) and from command threads (buttons).
// Like the dolly, each glide runs on its own thread at ~500 updates per second: at the
// heartbeat's 10 updates per second the camera visibly stepped.
// A glide stops early if a newer glide starts, a dolly starts, its target keyframe is removed,
// noclip is turned off, or the game closes (all of these set g_targetKeyframeIdx to -1 or bump
// g_glideGeneration).
void StartKeyframeGlide(const std::shared_ptr<Trainer>& trainer, bool goNext) {
    if (!trainer) return;
    if (!IsDlgButtonChecked(g_hwnd, NOCLIP_ENABLED)) return;

    float easingSpeed = g_easingSpeed ? GetWindowFloat(g_easingSpeed) : 1.0f;
    if (easingSpeed <= 0.0f) easingSpeed = 1.0f;
    const double seconds = 2.0 / easingSpeed; // Easing Speed 1.0 = 2 seconds per move, same pace as before

    auto startPos = trainer->GetCameraPos();
    auto startAng = trainer->GetCameraAng(); // [0] = yaw, [1] = pitch (radians)
    if (startPos.size() != 3 || startAng.size() != 2) return;
    const float startFov = trainer->GetFov();

    Keyframe target;
    int generation = 0;
    bool writesFov = false; // only when both ends have a real FOV (a failed read returns 0)
    {
        std::lock_guard<std::mutex> lock(g_keyframeMutex);
        if (g_keyframes.empty()) return;
        int targetIdx = -1;
        if (goNext) {
            int nextIdx = (g_currentKeyframeIdx < 0) ? 0 : g_currentKeyframeIdx + 1;
            if (nextIdx < (int)g_keyframes.size()) targetIdx = nextIdx;
        } else {
            if      (g_currentKeyframeIdx > 0) targetIdx = g_currentKeyframeIdx - 1;
            else if (g_currentKeyframeIdx < 0) targetIdx = 0;
        }
        if (targetIdx < 0) return;
        target = g_keyframes[targetIdx];
        if (target.pos.size() != 3 || target.ang.size() != 2) return;
        g_targetKeyframeIdx = targetIdx; // also tells a running dolly to stop
        generation = ++g_glideGeneration;
        writesFov = startFov > 0.0f && target.fov > 0.0f;
        g_moveOwnsFov = writesFov;
    }
    if (g_orbitRunning) g_orbitCancel = true; // the newest camera move wins

    std::thread([trainer, startPos, startAng, startFov, target, seconds, generation, writesFov] {
        SetCurrentThreadName(L"Keyframe Glide");
        HANDLE timer = CreateWaitableTimerExW(NULL, NULL, CREATE_WAITABLE_TIMER_HIGH_RESOLUTION, TIMER_ALL_ACCESS);

        const auto t0 = std::chrono::steady_clock::now();
        while (trainer->HeartbeatActive()) {
            {
                std::lock_guard<std::mutex> lock(g_keyframeMutex);
                if (g_glideGeneration != generation || g_targetKeyframeIdx < 0) break; // replaced or cancelled
            }

            double u = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() / seconds;
            bool finished = u >= 1.0;
            if (finished) u = 1.0;
            float s = (float)(u * u * (3.0 - 2.0 * u)); // smoothstep: slow start, fast middle, slow end

            trainer->SetCameraPos({
                startPos[0] + s * (target.pos[0] - startPos[0]),
                startPos[1] + s * (target.pos[1] - startPos[1]),
                startPos[2] + s * (target.pos[2] - startPos[2]),
            });
            trainer->SetCameraAng({
                startAng[0] + s * (target.ang[0] - startAng[0]),
                startAng[1] + s * (target.ang[1] - startAng[1]),
            });
            if (writesFov) {
                float fov = startFov + s * (target.fov - startFov);
                trainer->SetFov(fov);
                g_moveLastFov = fov;
            }

            if (finished) {
                {
                    std::lock_guard<std::mutex> lock(g_keyframeMutex);
                    if (g_glideGeneration == generation && g_targetKeyframeIdx >= 0) {
                        // g_targetKeyframeIdx (not a copy) because removing an earlier keyframe shifts it.
                        g_currentKeyframeIdx = g_targetKeyframeIdx;
                        g_targetKeyframeIdx = -1;
                    }
                }
                PostMessage(g_hwnd, KEYFRAME_REFRESH, 0, 0);
                break;
            }
            if (timer) {
                LARGE_INTEGER due;
                due.QuadPart = -20000; // 2 ms, in 100 ns units (negative = relative)
                SetWaitableTimer(timer, &due, 0, NULL, NULL, FALSE);
                WaitForSingleObject(timer, 10);
            } else {
                Sleep(1);
            }
        }
        if (timer) CloseHandle(timer);
        if (writesFov) PostMessage(g_hwnd, MOVE_DONE, (WPARAM)generation, 0);
    }).detach();
}

// Records the camera's current position, angle and FOV as a new keyframe at the end of the list.
void AddKeyframe(const std::shared_ptr<Trainer>& trainer) {
    if (!trainer) return;
    Keyframe kf;
    kf.pos = trainer->GetCameraPos();
    kf.ang = trainer->GetCameraAng();
    float fov = trainer->GetFov();
    kf.fov = fov > 0.0f ? fov : 0.0f;
    {
        std::lock_guard<std::mutex> lock(g_keyframeMutex);
        g_keyframes.push_back(kf);
        g_currentKeyframeIdx = (int)g_keyframes.size() - 1;
    }
    PostMessage(g_hwnd, KEYFRAME_REFRESH, 0, 0);
}

// --- CAMERA PATH (Play Path) ---
// Flies through every keyframe in one continuous move: a cut to keyframe 1, then an ease-in,
// a steady cruise, and an ease-out at the last keyframe.
// Straight mode: straight lines between keyframes, with sharp corners.
// Curved mode: a Bezier curve that passes through every keyframe. Each keyframe's handles point
// along the line from the previous keyframe to the next, a third of the segment long (the usual
// "auto" handles in animation software). Angles and FOV blend smoothly through the keyframes too,
// without overshooting past any keyframe's value.
namespace {
constexpr double kPi = 3.14159265358979323846;

// How much a turn or a zoom counts against distance travelled when sharing out the path's time:
// one radian of turning takes as long as travelling this far. Without it, a keyframe that only
// turns the camera (same position) would get no time at all and snap round.
constexpr double kMetersPerRadian = 8.0;

// Progress (0 to 1) along the path at time u (0 to 1): speeds up for the first `ramp` of the time,
// cruises at a constant speed, then slows down for the last `ramp`. The speed-ups follow smoothstep.
double CruiseEase(double u, double ramp) {
    if (u <= 0.0) return 0.0;
    if (u >= 1.0) return 1.0;
    const double vmax = 1.0 / (1.0 - ramp);
    auto rampDistance = [](double x) { return x * x * x - 0.5 * x * x * x * x; }; // integral of smoothstep
    if (u < ramp)       return vmax * ramp * rampDistance(u / ramp);
    if (u > 1.0 - ramp) return 1.0 - vmax * ramp * rampDistance((1.0 - u) / ramp);
    return vmax * (0.5 * ramp + (u - ramp));
}

struct CameraPath {
    bool curved = false;
    bool writesFov = false;
    std::vector<std::array<double, 3>> pos;
    std::vector<std::array<double, 3>> dir;          // unit handle direction at each keyframe (curved)
    std::vector<double> yaw, pitch, fov;
    std::vector<double> yawSlope, pitchSlope, fovSlope; // rate of change at each keyframe (curved)
    std::vector<double> weight;                       // share of the path's time, per segment
    std::vector<double> start;                        // total weight before each segment
    double total = 0.0;
};

// keys must hold at least 2 keyframes, each with 3 position and 2 angle values.
CameraPath BuildCameraPath(const std::vector<Keyframe>& keys, bool curved, float currentFov) {
    CameraPath path;
    path.curved = curved;
    const size_t n = keys.size();

    for (size_t k = 0; k < n; k++) {
        path.pos.push_back({keys[k].pos[0], keys[k].pos[1], keys[k].pos[2]});
        // Turn the short way round: keep each yaw within half a turn of the previous one.
        double y = keys[k].ang[0];
        if (k > 0) {
            while (y - path.yaw[k - 1] >  kPi) y -= 2.0 * kPi;
            while (y - path.yaw[k - 1] < -kPi) y += 2.0 * kPi;
        }
        path.yaw.push_back(y);
        path.pitch.push_back(keys[k].ang[1]);
        path.fov.push_back(keys[k].fov);
    }

    // Keyframes without a recorded FOV (loaded from an old file, or a failed read) use the
    // current FOV, or else the first recorded one. With no FOV anywhere, the path leaves it alone.
    float fillFov = currentFov;
    if (fillFov <= 0.0f) {
        for (const auto& kf : keys) if (kf.fov > 0.0f) { fillFov = kf.fov; break; }
    }
    path.writesFov = fillFov > 0.0f;
    for (auto& f : path.fov) if (f <= 0.0) f = fillFov;

    for (size_t i = 0; i + 1 < n; i++) {
        double dx = path.pos[i + 1][0] - path.pos[i][0];
        double dy = path.pos[i + 1][1] - path.pos[i][1];
        double dz = path.pos[i + 1][2] - path.pos[i][2];
        double w = sqrt(dx * dx + dy * dy + dz * dz);
        w = (std::max)(w, kMetersPerRadian * fabs(path.yaw[i + 1] - path.yaw[i]));
        w = (std::max)(w, kMetersPerRadian * fabs(path.pitch[i + 1] - path.pitch[i]));
        if (path.writesFov) w = (std::max)(w, kMetersPerRadian * fabs(path.fov[i + 1] - path.fov[i]) * kPi / 180.0);
        w = (std::max)(w, 0.001);
        path.start.push_back(path.total);
        path.weight.push_back(w);
        path.total += w;
    }

    // Bezier handle directions: along the line from the previous keyframe to the next one.
    for (size_t k = 0; k < n; k++) {
        size_t a = k == 0 ? 0 : k - 1;
        size_t b = k == n - 1 ? n - 1 : k + 1;
        std::array<double, 3> d = {
            path.pos[b][0] - path.pos[a][0],
            path.pos[b][1] - path.pos[a][1],
            path.pos[b][2] - path.pos[a][2],
        };
        double len = sqrt(d[0] * d[0] + d[1] * d[1] + d[2] * d[2]);
        if (len > 1e-6) { d[0] /= len; d[1] /= len; d[2] /= len; }
        else            { d = {0.0, 0.0, 0.0}; }
        path.dir.push_back(d);
    }

    // Rates of change for angles and FOV at each keyframe. At a keyframe where the value turns
    // back (a local high or low point), the rate is 0, so the curve never overshoots past it.
    auto slopes = [&](const std::vector<double>& v) {
        std::vector<double> s(n - 1), m(n);
        for (size_t i = 0; i + 1 < n; i++) s[i] = (v[i + 1] - v[i]) / path.weight[i];
        m[0] = s[0];
        m[n - 1] = s[n - 2];
        for (size_t k = 1; k + 1 < n; k++) {
            m[k] = (s[k - 1] * s[k] > 0.0) ? 2.0 * s[k - 1] * s[k] / (s[k - 1] + s[k]) : 0.0;
        }
        return m;
    };
    path.yawSlope   = slopes(path.yaw);
    path.pitchSlope = slopes(path.pitch);
    path.fovSlope   = slopes(path.fov);
    return path;
}

struct CameraSample {
    std::vector<float> pos, ang;
    float fov = 0.0f;
};

// The camera at `progress` (0 to path.total) along the path.
CameraSample SampleCameraPath(const CameraPath& path, double progress) {
    size_t i = 0;
    while (i + 1 < path.weight.size() && progress >= path.start[i + 1]) i++;
    double t = (progress - path.start[i]) / path.weight[i];
    t = t < 0.0 ? 0.0 : (t > 1.0 ? 1.0 : t);
    const double w = path.weight[i];

    auto blend = [&](const std::vector<double>& v, const std::vector<double>& slope) {
        if (!path.curved) return v[i] + t * (v[i + 1] - v[i]);
        // Cubic Hermite curve (the same family as Bezier, described by rates instead of handles).
        double t2 = t * t, t3 = t2 * t;
        return (2 * t3 - 3 * t2 + 1) * v[i] + (t3 - 2 * t2 + t) * w * slope[i]
             + (-2 * t3 + 3 * t2)    * v[i + 1] + (t3 - t2)     * w * slope[i + 1];
    };

    CameraSample out;
    const auto& p0 = path.pos[i];
    const auto& p3 = path.pos[i + 1];
    if (!path.curved) {
        for (int c = 0; c < 3; c++) out.pos.push_back((float)(p0[c] + t * (p3[c] - p0[c])));
    } else {
        double dx = p3[0] - p0[0], dy = p3[1] - p0[1], dz = p3[2] - p0[2];
        double handle = sqrt(dx * dx + dy * dy + dz * dz) / 3.0;
        double u = 1.0 - t;
        for (int c = 0; c < 3; c++) {
            double p1 = p0[c] + path.dir[i][c] * handle;
            double p2 = p3[c] - path.dir[i + 1][c] * handle;
            out.pos.push_back((float)(u * u * u * p0[c] + 3 * u * u * t * p1 + 3 * u * t * t * p2 + t * t * t * p3[c]));
        }
    }
    // The yaw was unwrapped to turn the short way; bring it back into -pi..pi, as the game stores it.
    out.ang = {(float)std::remainder(blend(path.yaw, path.yawSlope), 2.0 * kPi), (float)blend(path.pitch, path.pitchSlope)};
    out.fov = path.writesFov ? (float)blend(path.fov, path.fovSlope) : 0.0f;
    return out;
}
} // namespace

// Plays every keyframe as one continuous move. Pressing it again while the path plays stops it.
// Called from the UI thread (heartbeat hotkey poll) and from command threads (the button).
void StartPathPlayback(const std::shared_ptr<Trainer>& trainer) {
    if (!trainer) return;
    auto fail = [] { MessageBeep(MB_ICONHAND); }; // the game is usually fullscreen, so beep

    {
        std::lock_guard<std::mutex> lock(g_keyframeMutex);
        if (g_pathGeneration != 0 && g_pathGeneration == g_glideGeneration && g_targetKeyframeIdx >= 0) {
            g_targetKeyframeIdx = -1; // a path is playing: stop it
            return;
        }
    }

    // Read the controls before taking the keyframe lock: from a command thread these calls wait on
    // the UI thread, which may itself be waiting for the lock.
    if (!IsDlgButtonChecked(g_hwnd, NOCLIP_ENABLED)) return fail();
    const float seconds = g_pathSeconds ? GetWindowFloat(g_pathSeconds) : 0.0f;
    if (!(seconds > 0.0f)) return fail();
    const bool curved = IsDlgButtonChecked(g_hwnd, PATH_CURVED) != 0;
    const float currentFov = trainer->GetFov();

    CameraPath path;
    int generation = 0;
    int lastIdx = 0;
    {
        std::lock_guard<std::mutex> lock(g_keyframeMutex);
        if (g_keyframes.size() < 2) return fail();
        for (const auto& kf : g_keyframes) {
            if (kf.pos.size() != 3 || kf.ang.size() != 2) return fail();
        }
        path = BuildCameraPath(g_keyframes, curved, currentFov);
        lastIdx = (int)g_keyframes.size() - 1;
        g_targetKeyframeIdx = lastIdx; // also tells a running dolly to stop
        generation = ++g_glideGeneration;
        g_pathGeneration = generation;
        g_moveOwnsFov = path.writesFov;
    }
    if (g_orbitRunning) g_orbitCancel = true; // the newest camera move wins

    // Ease in and out over 1.5 seconds, or a quarter of the path each if it's shorter than 6 seconds.
    const double ramp = (std::min)(0.25, 1.5 / seconds);

    std::thread([trainer, path = std::move(path), seconds, ramp, generation] {
        SetCurrentThreadName(L"Camera Path");
        HANDLE timer = CreateWaitableTimerExW(NULL, NULL, CREATE_WAITABLE_TIMER_HIGH_RESOLUTION, TIMER_ALL_ACCESS);

        const auto t0 = std::chrono::steady_clock::now();
        while (trainer->HeartbeatActive()) {
            {
                std::lock_guard<std::mutex> lock(g_keyframeMutex);
                if (g_glideGeneration != generation || g_targetKeyframeIdx < 0) break; // replaced or cancelled
            }

            double u = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() / seconds;
            bool finished = u >= 1.0;
            CameraSample cam = SampleCameraPath(path, finished ? path.total : CruiseEase(u, ramp) * path.total);

            trainer->SetCameraPos(cam.pos);
            trainer->SetCameraAng(cam.ang);
            if (path.writesFov && cam.fov > 0.0f) {
                trainer->SetFov(cam.fov);
                g_moveLastFov = cam.fov;
            }

            if (finished) {
                {
                    std::lock_guard<std::mutex> lock(g_keyframeMutex);
                    if (g_glideGeneration == generation && g_targetKeyframeIdx >= 0) {
                        g_currentKeyframeIdx = g_targetKeyframeIdx; // the last keyframe
                        g_targetKeyframeIdx = -1;
                    }
                }
                PostMessage(g_hwnd, KEYFRAME_REFRESH, 0, 0);
                break;
            }
            if (timer) {
                LARGE_INTEGER due;
                due.QuadPart = -20000; // 2 ms, in 100 ns units (negative = relative)
                SetWaitableTimer(timer, &due, 0, NULL, NULL, FALSE);
                WaitForSingleObject(timer, 10);
            } else {
                Sleep(1);
            }
        }
        if (timer) CloseHandle(timer);
        if (path.writesFov) PostMessage(g_hwnd, MOVE_DONE, (WPARAM)generation, 0);
    }).detach();
}

// --- ORBIT ---
// Like SetDollyStatus: safe from any thread, the UI thread shows the text (ORBIT_STATUS).
void SetOrbitStatus(const std::wstring& text) {
    {
        std::lock_guard<std::mutex> lock(g_dollyMutex);
        g_orbitStatusText = text;
    }
    PostMessage(g_hwnd, ORBIT_STATUS, 0, 0);
}

// Starts circling the marked subject, or, if an orbit is running, eases it to a stop.
// The camera keeps its current distance and height from the subject, so where you start the orbit
// from sets the shot. It turns to face the subject while it speeds up, then always faces it.
// Called from the UI thread (heartbeat hotkey poll) and from command threads (the button).
void ToggleOrbit(const std::shared_ptr<Trainer>& trainer) {
    if (!trainer) return;
    if (g_orbitRunning.exchange(true)) {
        if (!g_orbitStopRequested.exchange(true)) SetOrbitStatus(L"Slowing to a stop");
        return;
    }
    auto fail = [](const std::wstring& message) {
        g_orbitRunning = false;
        MessageBeep(MB_ICONHAND); // the game is usually fullscreen, so beep
        SetOrbitStatus(message);
    };

    // Read the controls first (from a command thread these wait on the UI thread).
    if (!IsDlgButtonChecked(g_hwnd, NOCLIP_ENABLED)) return fail(L"Turn on noclip");
    const float degreesPerSecond = g_orbitSpeed ? GetWindowFloat(g_orbitSpeed) : 0.0f;
    if (!std::isfinite(degreesPerSecond) || degreesPerSecond == 0.0f) return fail(L"Speed can't be 0");

    std::vector<float> subject;
    {
        std::lock_guard<std::mutex> lock(g_dollyMutex);
        subject = g_dollySubject;
    }
    if (subject.size() != 3) return fail(L"Mark a subject first");

    auto startPos = trainer->GetCameraPos();
    auto startAng = trainer->GetCameraAng(); // [0] = yaw, [1] = pitch (radians)
    if (startPos.size() != 3 || startAng.size() != 2) return fail(L"Can't read camera");

    const double dx = startPos[0] - subject[0];
    const double dy = startPos[1] - subject[1];
    const double radius = sqrt(dx * dx + dy * dy);       // horizontal distance, kept for the whole orbit
    const double height = startPos[2] - subject[2];       // height above the subject, also kept
    if (radius < 0.5) return fail(L"Too close to subject");

    // The newest camera move wins: stop any glide, path or dolly.
    {
        std::lock_guard<std::mutex> lock(g_keyframeMutex);
        g_targetKeyframeIdx = -1;
    }
    if (g_dollyRunning) g_dollyCancel = true;
    g_orbitStopRequested = false;
    g_orbitCancel = false;

    std::wstring status(80, L'\0');
    int len = swprintf_s(status.data(), status.size(), L"%s, %.0f m out",
        degreesPerSecond > 0.0f ? L"Right" : L"Left", radius);
    status.resize(len > 0 ? len : 0);
    SetOrbitStatus(status);

    constexpr double kPi = 3.14159265358979323846;
    const double omega = degreesPerSecond * kPi / 180.0; // radians per second; positive moves the camera to its right
    const double startTheta = atan2(dy, dx);              // the camera's angle around the subject
    // Facing the subject from angle theta means yaw = theta + pi. The camera may not face it yet,
    // so start from its own aim and blend that offset away while the orbit speeds up.
    const double lookPitch = atan2(-height, radius);
    const double yawOffset   = std::remainder(startTheta + kPi - startAng[0], 2.0 * kPi);
    const double pitchOffset = lookPitch - startAng[1];

    std::thread([trainer, subject, radius, height, omega, startTheta, lookPitch, yawOffset, pitchOffset] {
        SetCurrentThreadName(L"Orbit");
        HANDLE timer = CreateWaitableTimerExW(NULL, NULL, CREATE_WAITABLE_TIMER_HIGH_RESOLUTION, TIMER_ALL_ACCESS);

        constexpr double kRamp = 1.5; // seconds to speed up, and to slow down when stopped
        auto smoothstep = [](double x) { x = x < 0.0 ? 0.0 : (x > 1.0 ? 1.0 : x); return x * x * (3.0 - 2.0 * x); };

        const auto t0 = std::chrono::steady_clock::now();
        auto last = t0;
        double theta = startTheta;
        double speedFactor = 0.0;     // 0 to 1, how much of the full speed we're at
        double stopAt = -1.0;         // time the stop was requested, or -1
        double speedFactorAtStop = 0.0;
        bool finished = false;
        while (!g_orbitCancel && trainer->HeartbeatActive()) {
            const auto now = std::chrono::steady_clock::now();
            const double t  = std::chrono::duration<double>(now - t0).count();
            const double dt = std::chrono::duration<double>(now - last).count();
            last = now;

            if (stopAt < 0.0 && g_orbitStopRequested) {
                stopAt = t;
                speedFactorAtStop = speedFactor;
            }
            if (stopAt < 0.0) {
                speedFactor = smoothstep(t / kRamp);
            } else {
                double x = (t - stopAt) / kRamp;
                speedFactor = speedFactorAtStop * (1.0 - smoothstep(x));
                if (x >= 1.0) finished = true;
            }
            theta += omega * speedFactor * dt;

            const double aim = smoothstep(t / kRamp); // 0 = the camera's own starting aim, 1 = facing the subject
            trainer->SetCameraPos({
                (float)(subject[0] + radius * cos(theta)),
                (float)(subject[1] + radius * sin(theta)),
                (float)(subject[2] + height),
            });
            trainer->SetCameraAng({
                (float)std::remainder(theta + kPi - (1.0 - aim) * yawOffset, 2.0 * kPi),
                (float)(lookPitch - (1.0 - aim) * pitchOffset),
            });

            if (finished) break;
            if (timer) {
                LARGE_INTEGER due;
                due.QuadPart = -20000; // 2 ms, in 100 ns units (negative = relative)
                SetWaitableTimer(timer, &due, 0, NULL, NULL, FALSE);
                WaitForSingleObject(timer, 10);
            } else {
                Sleep(1);
            }
        }
        if (timer) CloseHandle(timer);
        SetOrbitStatus(finished ? L"Stopped" : L"Interrupted");
        g_orbitRunning = false;
    }).detach();
}

// --- DRONE ENGINE ---
// I/K move forward/back along the full look direction, J/L strafe level, numpad 8/2 move straight up/down,
// with momentum. Started by the heartbeat while Cinematic Z-Smoothing is ticked; exits when it's unticked
// or the game closes. Paused while a glide, path, dolly or orbit moves the camera.
// Top speed is kSpeedScale x Noclip Speed metres per second. The old heartbeat version moved 0.01 x Noclip Speed
// per ~0.1 s tick (0.1x per second) with 5%-per-tick momentum (90% of full speed after ~4.5 s); once the motion
// was smooth both felt far too slow. Tuned by the user: 4x the old speed, so the drone is right at the same
// Noclip Speed that suits WASD, and it reaches 90% of full speed (or stops) in about kRampSeconds.
// Pressing the game's own W/A/S/D drops the drone's momentum at once, so noclip movement takes over cleanly.
void DroneThread(std::shared_ptr<Trainer> trainer) {
    SetCurrentThreadName(L"Drone");
    HANDLE timer = CreateWaitableTimerExW(NULL, NULL, CREATE_WAITABLE_TIMER_HIGH_RESOLUTION, TIMER_ALL_ACCESS);

    constexpr double kSpeedScale  = 0.4;                  // top speed in metres per second, per unit of Noclip Speed
    constexpr double kRampSeconds = 0.8;                  // time to reach 90% of full speed, or to slow to 10% of it
    const double kResponse = log(10.0) / kRampSeconds;   // per second: how fast the speed catches up with the keys
    double curFwd = 0.0, curRight = 0.0, curUp = 0.0; // metres per second
    // The position is tracked in double precision: adding a few millimetres at a time to a float far from
    // the origin would round unevenly. If the game moved the camera (noclip WASD), its value is picked up.
    bool tracking = false;
    double exact[3] = {};
    std::vector<float> lastWritten;
    auto last = std::chrono::steady_clock::now();

    while (g_droneOn && trainer->HeartbeatActive()) {
        const auto now = std::chrono::steady_clock::now();
        double dt = std::chrono::duration<double>(now - last).count();
        last = now;
        if (dt > 0.05) dt = 0.05; // after a stall, don't lurch

        bool otherMove;
        {
            std::lock_guard<std::mutex> lock(g_keyframeMutex);
            otherMove = g_targetKeyframeIdx >= 0;
        }
        otherMove = otherMove || g_dollyRunning || g_orbitRunning;
        const bool wasdHeld = (GetAsyncKeyState('W') & 0x8000) || (GetAsyncKeyState('A') & 0x8000)
                           || (GetAsyncKeyState('S') & 0x8000) || (GetAsyncKeyState('D') & 0x8000);

        if (otherMove || wasdHeld) {
            // Another move (or the game's noclip WASD) owns the camera. Drop any momentum so the drone
            // doesn't keep drifting once it ends.
            curFwd = curRight = curUp = 0.0;
            tracking = false;
        } else {
            const double speed = kSpeedScale * g_droneSpeed;
            const double targetFwd   = ((GetAsyncKeyState('I') & 0x8000) ? speed : 0.0) - ((GetAsyncKeyState('K') & 0x8000) ? speed : 0.0);
            const double targetRight = ((GetAsyncKeyState('L') & 0x8000) ? speed : 0.0) - ((GetAsyncKeyState('J') & 0x8000) ? speed : 0.0);
            const double targetUp    = ((GetAsyncKeyState(VK_NUMPAD8) & 0x8000) ? speed : 0.0) - ((GetAsyncKeyState(VK_NUMPAD2) & 0x8000) ? speed : 0.0);

            const double blend = 1.0 - exp(-kResponse * dt);
            curFwd   += (targetFwd   - curFwd)   * blend;
            curRight += (targetRight - curRight) * blend;
            curUp    += (targetUp    - curUp)    * blend;

            if (fabs(curFwd) > 0.001 || fabs(curRight) > 0.001 || fabs(curUp) > 0.001) {
                // The camera angle is two floats in radians: [0] = yaw, [1] = pitch (positive = up, Z is up).
                // It is NOT a quaternion -- reading it as one made the movement direction depend on the heading.
                auto ang = trainer->GetCameraAng();
                auto pos = trainer->GetCameraPos();
                if (ang.size() == 2 && pos.size() == 3) {
                    if (!tracking || pos != lastWritten) {
                        for (int i = 0; i < 3; i++) exact[i] = pos[i];
                        tracking = true;
                    }
                    const double yaw = ang[0], pitch = ang[1];
                    // Forward follows the full look direction (like noclip W/S); right stays level (like A/D);
                    // up/down is straight up/down in the world.
                    exact[0] += (curFwd * cos(pitch) * cos(yaw) + curRight * sin(yaw)) * dt;
                    exact[1] += (curFwd * cos(pitch) * sin(yaw) - curRight * cos(yaw)) * dt;
                    exact[2] += (curFwd * sin(pitch) + curUp) * dt;
                    exact[2] = CLAMP(exact[2], -10000.0, 10000.0);
                    lastWritten = { (float)exact[0], (float)exact[1], (float)exact[2] };
                    trainer->SetCameraPos(lastWritten);
                }
            } else {
                tracking = false; // standing still: re-read the position when we next move
            }
        }

        if (timer) {
            LARGE_INTEGER due;
            due.QuadPart = -20000; // 2 ms, in 100 ns units (negative = relative)
            SetWaitableTimer(timer, &due, 0, NULL, NULL, FALSE);
            WaitForSingleObject(timer, 10);
        } else {
            Sleep(1);
        }
    }
    if (timer) CloseHandle(timer);
    g_droneThreadRunning = false;
}

// --- LOOK-AT LOCK ---
// Turns the lock on or off. While on, a ~500 Hz thread keeps turning the camera to face the marked
// subject, so you can fly past things (drone keys or noclip WASD) with the subject held in frame.
// It pauses while a glide, path, dolly or orbit runs (they aim the camera themselves), and each time it
// takes over it eases from the camera's current aim to the subject instead of snapping.
// Called from the UI thread (heartbeat hotkey poll, noclip off, game closed) and from command threads.
void SetLookAtLock(const std::shared_ptr<Trainer>& trainer, bool on) {
    if (!on) {
        g_lookAtOn = false;
        CheckDlgButton(g_hwnd, LOOK_AT_LOCK, false);
        return;
    }
    if (!trainer) return;
    if (!IsDlgButtonChecked(g_hwnd, NOCLIP_ENABLED)) {
        MessageBeep(MB_ICONHAND); // the game is usually fullscreen, so beep
        return;
    }
    bool haveSubject;
    {
        std::lock_guard<std::mutex> lock(g_dollyMutex);
        haveSubject = g_dollySubject.size() == 3;
    }
    if (!haveSubject) {
        MessageBeep(MB_ICONHAND);
        SetDollyStatus(L"Mark a subject first (Ctrl+4)"); // takes g_dollyMutex itself, so not inside the lock
        return;
    }
    CheckDlgButton(g_hwnd, LOOK_AT_LOCK, true);
    g_lookAtOn = true;
    if (g_lookAtThreadRunning.exchange(true)) return; // a lock thread is already running; it carries on

    std::thread([trainer] {
        SetCurrentThreadName(L"Look-at Lock");
        HANDLE timer = CreateWaitableTimerExW(NULL, NULL, CREATE_WAITABLE_TIMER_HIGH_RESOLUTION, TIMER_ALL_ACCESS);

        constexpr double kPi = 3.14159265358979323846;
        constexpr double kBlend = 0.75;   // seconds to ease from the camera's own aim to the subject
        constexpr double kTooClose = 1.0; // closer than this (metres) the aim would spin, so let go
        auto smoothstep = [](double x) { x = x < 0.0 ? 0.0 : (x > 1.0 ? 1.0 : x); return x * x * (3.0 - 2.0 * x); };

        bool engaged = false;          // false = the next write starts a fresh ease-in
        auto engagedAt = std::chrono::steady_clock::now();
        double yawOffset = 0.0, pitchOffset = 0.0; // camera's own aim minus the subject aim, at engage time
        double lastYaw = 0.0;
        std::vector<float> lastSubject;

        for (;;) {
            if (!g_lookAtOn || !trainer->HeartbeatActive()) {
                g_lookAtThreadRunning = false;
                // Switched back on in the instant we were stopping? Keep going (unless a new thread took over).
                if (g_lookAtOn && trainer->HeartbeatActive() && !g_lookAtThreadRunning.exchange(true)) {
                    engaged = false;
                    continue;
                }
                break;
            }

            bool otherMove;
            {
                std::lock_guard<std::mutex> lock(g_keyframeMutex);
                otherMove = g_targetKeyframeIdx >= 0;
            }
            otherMove = otherMove || g_dollyRunning || g_orbitRunning;

            std::vector<float> subject;
            {
                std::lock_guard<std::mutex> lock(g_dollyMutex);
                subject = g_dollySubject;
            }
            if (subject != lastSubject) engaged = false; // re-marked: ease to the new subject
            lastSubject = subject;

            if (otherMove || subject.size() != 3) {
                engaged = false;
            } else {
                auto pos = trainer->GetCameraPos();
                if (pos.size() == 3) {
                    const double dx = subject[0] - pos[0];
                    const double dy = subject[1] - pos[1];
                    const double dz = subject[2] - pos[2];
                    const double flat = sqrt(dx * dx + dy * dy);
                    if (sqrt(flat * flat + dz * dz) < kTooClose) {
                        engaged = false; // sitting on the subject: leave the aim alone
                    } else {
                        // Directly above or below the subject the heading is undefined, so hold it.
                        const double yaw = flat > 0.1 ? atan2(dy, dx) : lastYaw;
                        const double pitch = atan2(dz, flat);
                        lastYaw = yaw;
                        if (!engaged) {
                            auto ang = trainer->GetCameraAng(); // [0] = yaw, [1] = pitch (radians)
                            if (ang.size() == 2) {
                                yawOffset   = std::remainder(ang[0] - yaw, 2.0 * kPi);
                                pitchOffset = ang[1] - pitch;
                            } else {
                                yawOffset = pitchOffset = 0.0;
                            }
                            engagedAt = std::chrono::steady_clock::now();
                            engaged = true;
                        }
                        const double t = std::chrono::duration<double>(std::chrono::steady_clock::now() - engagedAt).count();
                        const double keep = 1.0 - smoothstep(t / kBlend); // how much of the camera's own aim is left
                        trainer->SetCameraAng({
                            (float)std::remainder(yaw + keep * yawOffset, 2.0 * kPi),
                            (float)(pitch + keep * pitchOffset),
                        });
                    }
                }
            }

            if (timer) {
                LARGE_INTEGER due;
                due.QuadPart = -20000; // 2 ms, in 100 ns units (negative = relative)
                SetWaitableTimer(timer, &due, 0, NULL, NULL, FALSE);
                WaitForSingleObject(timer, 10);
            } else {
                Sleep(1);
            }
        }
        if (timer) CloseHandle(timer);
    }).detach();
}

// --- SAVE / LOAD PATH ---
// Keyframe sets are saved as plain text, so they can be read and tweaked in Notepad.
// These run on the UI thread (see WM_COMMAND): the file dialogs belong there.
std::wstring GetCameraPathFolder() {
    std::wstring folder;
    PWSTR outPath = nullptr;
    if (SUCCEEDED(SHGetKnownFolderPath(FOLDERID_Documents, 0, NULL, &outPath))) folder = outPath;
    CoTaskMemFree(outPath);
    if (folder.empty()) return folder;
    folder += L"\\Witness Visualizer\\Camera Paths";
    SHCreateDirectoryExW(NULL, folder.c_str(), NULL); // does nothing if it already exists
    return folder;
}

void ShowPathFileError(const std::wstring& message) {
    MessageBoxW(g_hwnd, message.c_str(), L"Camera path", MB_OK | MB_ICONWARNING);
}

void SaveCameraPath() {
    std::vector<Keyframe> keys;
    {
        std::lock_guard<std::mutex> lock(g_keyframeMutex);
        keys = g_keyframes;
    }
    if (keys.empty()) return ShowPathFileError(L"There are no keyframes to save yet.");

    std::wstring folder = GetCameraPathFolder();
    wchar_t fileName[MAX_PATH] = L"";
    OPENFILENAMEW ofn = {};
    ofn.lStructSize = sizeof(ofn);
    ofn.hwndOwner = g_hwnd;
    ofn.lpstrFilter = L"Camera path (*.txt)\0*.txt\0All files (*.*)\0*.*\0";
    ofn.lpstrFile = fileName;
    ofn.nMaxFile = MAX_PATH;
    ofn.lpstrInitialDir = folder.empty() ? nullptr : folder.c_str();
    ofn.lpstrDefExt = L"txt";
    ofn.lpstrTitle = L"Save camera path";
    ofn.Flags = OFN_OVERWRITEPROMPT | OFN_PATHMUSTEXIST | OFN_NOCHANGEDIR;
    if (!GetSaveFileNameW(&ofn)) return; // cancelled

    FILE* file = nullptr;
    if (_wfopen_s(&file, fileName, L"w") != 0 || !file) return ShowPathFileError(L"Couldn't write that file.");
    fprintf(file, "# Witness Visualizer camera path\n");
    fprintf(file, "# key: X Y Z yaw pitch FOV (yaw and pitch in radians, FOV in degrees, 0 = not recorded)\n");
    fprintf(file, "path_seconds %.9g\n", GetWindowFloat(g_pathSeconds));
    fprintf(file, "easing_speed %.9g\n", GetWindowFloat(g_easingSpeed));
    fprintf(file, "curved %d\n", IsDlgButtonChecked(g_hwnd, PATH_CURVED) ? 1 : 0);
    for (const auto& kf : keys) {
        if (kf.pos.size() != 3 || kf.ang.size() != 2) continue;
        fprintf(file, "key %.9g %.9g %.9g %.9g %.9g %.9g\n", kf.pos[0], kf.pos[1], kf.pos[2], kf.ang[0], kf.ang[1], kf.fov);
    }
    bool failed = ferror(file) != 0;
    if (fclose(file) != 0) failed = true;
    if (failed) ShowPathFileError(L"Something went wrong while writing that file.");
}

void LoadCameraPath() {
    std::wstring folder = GetCameraPathFolder();
    wchar_t fileName[MAX_PATH] = L"";
    OPENFILENAMEW ofn = {};
    ofn.lStructSize = sizeof(ofn);
    ofn.hwndOwner = g_hwnd;
    ofn.lpstrFilter = L"Camera path (*.txt)\0*.txt\0All files (*.*)\0*.*\0";
    ofn.lpstrFile = fileName;
    ofn.nMaxFile = MAX_PATH;
    ofn.lpstrInitialDir = folder.empty() ? nullptr : folder.c_str();
    ofn.lpstrTitle = L"Load camera path";
    ofn.Flags = OFN_FILEMUSTEXIST | OFN_PATHMUSTEXIST | OFN_NOCHANGEDIR;
    if (!GetOpenFileNameW(&ofn)) return; // cancelled

    std::ifstream file(fileName);
    if (!file) return ShowPathFileError(L"Couldn't open that file.");

    std::vector<Keyframe> keys;
    float pathSeconds = 0.0f, easingSpeed = 0.0f;
    int curved = -1;
    std::string line;
    int lineNo = 0;
    while (std::getline(file, line)) {
        lineNo++;
        char name[32] = {};
        if (sscanf_s(line.c_str(), " %31s", name, (unsigned)sizeof(name)) != 1 || name[0] == '#') continue;

        if (strcmp(name, "key") == 0) {
            float v[6] = {};
            int count = sscanf_s(line.c_str(), " key %f %f %f %f %f %f", &v[0], &v[1], &v[2], &v[3], &v[4], &v[5]);
            bool valid = count >= 5;
            for (int c = 0; c < count; c++) if (!std::isfinite(v[c])) valid = false;
            if (!valid) return ShowPathFileError(L"Line " + std::to_wstring(lineNo) + L" isn't a valid keyframe. Nothing was loaded.");
            Keyframe kf;
            kf.pos = {v[0], v[1], v[2]};
            kf.ang = {v[3], v[4]};
            kf.fov = (count >= 6 && v[5] > 0.0f) ? v[5] : 0.0f;
            keys.push_back(kf);
        } else if (strcmp(name, "path_seconds") == 0) {
            sscanf_s(line.c_str(), " path_seconds %f", &pathSeconds);
        } else if (strcmp(name, "easing_speed") == 0) {
            sscanf_s(line.c_str(), " easing_speed %f", &easingSpeed);
        } else if (strcmp(name, "curved") == 0) {
            sscanf_s(line.c_str(), " curved %d", &curved);
        }
        // Other lines are ignored, so a file from a newer version still loads.
    }
    if (keys.empty()) return ShowPathFileError(L"No keyframes found in that file.");

    size_t existing = 0;
    {
        std::lock_guard<std::mutex> lock(g_keyframeMutex);
        existing = g_keyframes.size();
    }
    if (existing > 0) {
        std::wstring question = L"Replace the " + std::to_wstring(existing) + L" current keyframes with the "
            + std::to_wstring(keys.size()) + L" in this file?";
        if (MessageBoxW(g_hwnd, question.c_str(), L"Load camera path", MB_YESNO | MB_ICONQUESTION) != IDYES) return;
    }

    {
        std::lock_guard<std::mutex> lock(g_keyframeMutex);
        g_keyframes = keys;
        g_currentKeyframeIdx = -1; // Next goes to keyframe 1
        g_targetKeyframeIdx = -1;  // stops any glide or path that's playing
    }
    if (std::isfinite(pathSeconds) && pathSeconds > 0.0f) SetFloatText(g_pathSeconds, pathSeconds);
    if (std::isfinite(easingSpeed) && easingSpeed > 0.0f) SetFloatText(g_easingSpeed, easingSpeed);
    if (curved >= 0) CheckDlgButton(g_hwnd, PATH_CURVED, curved != 0);
    RefreshKeyframeList();
}

LRESULT CALLBACK WndProc(HWND hwnd, UINT message, WPARAM wParam, LPARAM lParam) {
    switch (message) {
        case WM_DESTROY:
        {
            std::weak_ptr<Trainer> trainer = g_trainer;

            // Signal to stop all work on background threads (and not start new work)
            g_trainer->StopHeartbeat();

            // Pump messages until (presumably) all threads are done with work
            while (trainer.use_count() > 1) {
                MSG msg;
                if (PeekMessage(&msg, nullptr, 0, 0, PM_REMOVE)) {
                    TranslateMessage(&msg);
                    DispatchMessage(&msg);
                }
            }

            // Free the (presumed) last reference
            g_trainer = nullptr;

            // Pump messages until all threads are *actually* done with work.
            while (trainer.use_count() > 0) {
                MSG msg;
                if (PeekMessage(&msg, nullptr, 0, 0, PM_REMOVE)) {
                    TranslateMessage(&msg);
                    DispatchMessage(&msg);
                }
            }

            // Now that the trainer's destructor has finally run, we are safe to tear down the system.
            PostQuitMessage(0);
            return 0;
        }
        case WM_ERASEBKGND:
        {
            RECT rc;
            ::GetClientRect(hwnd, &rc);
            HBRUSH brush = CreateSolidBrush(RGB(255,255,255));
            FillRect((HDC)wParam, &rc, brush);
            DeleteObject(brush);
            return TRUE;
        }
        case WM_CTLCOLORSTATIC:
            // Get rid of the gross gray background. https://stackoverflow.com/a/4495814
            SetTextColor((HDC)wParam, RGB(0, 0, 0));
            SetBkColor((HDC)wParam, RGB(255, 255, 255));
            SetBkMode((HDC)wParam, OPAQUE);
            static HBRUSH s_solidBrush = CreateSolidBrush(RGB(255, 255, 255));
            return (LRESULT)s_solidBrush;
        case HEARTBEAT:
            if (!g_trainer || !g_trainer->HeartbeatActive()) break; // We are shutting down, do not process any actions
            switch ((ProcStatus)wParam) {
            case ProcStatus::Stopped:
            case ProcStatus::NotRunning:
                g_dollyCancel = true; // stop writing to a game that's gone
                if (g_orbitRunning) g_orbitCancel = true;
                if (g_lookAtOn) SetLookAtLock(g_trainer, false);
                g_droneOn = false; // the drone thread exits; the Running heartbeat restarts it when the game is back
                {
                    std::lock_guard<std::mutex> lock(g_keyframeMutex);
                    g_targetKeyframeIdx = -1; // same for a keyframe glide
                }
                // Reset the title & launch text but nothing else (trainer manages itself).
                SetStringText(g_hwnd, WINDOW_TITLE);
                SetStringText(g_activateGame, L"Launch game");
                break;
            case ProcStatus::Started:
                // Process just started, enforce our settings.
                SetStringText(g_hwnd, L"Attaching to The Witness...");
                [[fallthrough]];
            case ProcStatus::Reload:
                // Or, we started a new game / loaded a save, in which case some of the entity data might have been reset. Basically the same.
                SetStringText(g_hwnd, WINDOW_TITLE);
                SetActivePanel(-1);
                previousPanel = -1;
                g_trainer->SetNoclipSpeed(GetWindowFloat(g_noclipSpeed));
                g_trainer->SetSprintSpeed(GetWindowFloat(g_sprintSpeed));
                {
                    float fov = GetWindowFloat(g_fovCurrent);
                    if (fov > 0.0f) g_trainer->SetFov(fov);
                }
                g_trainer->SetNoclip(IsDlgButtonChecked(hwnd, NOCLIP_ENABLED));
                g_trainer->SetCanSave(IsDlgButtonChecked(hwnd, CAN_SAVE));
                g_trainer->SetRandomDoorsPractice(IsDlgButtonChecked(hwnd, DOORS_PRACTICE));
                g_trainer->SetInfiniteChallenge(IsDlgButtonChecked(hwnd, INFINITE_CHALLENGE));
                g_trainer->SetConsoleOpen(IsDlgButtonChecked(hwnd, OPEN_CONSOLE));
                g_trainer->SetEPOverlay(IsDlgButtonChecked(hwnd, EP_OVERLAY));
                g_trainer->SetChallengePillarsPractice(true);
                SetStringText(g_activateGame, L"Switch to game");
                break;
            case ProcStatus::AlreadyRunning:
                // Process was already running, and we just started. Load settings from the game.
                SetStringText(g_hwnd, WINDOW_TITLE);
                SetFloatText(g_noclipSpeed, g_trainer->GetNoclipSpeed());
                SetFloatText(g_sprintSpeed, g_trainer->GetSprintSpeed());
                {
                    float fov = (float)g_trainer->GetFov();
                    if (fov > 0.0f) SetFloatText(g_fovCurrent, fov);
                }
                CheckDlgButton(hwnd, NOCLIP_ENABLED, g_trainer->GetNoclip());
                EnableWindow(g_flyUp, g_trainer->GetNoclip());
                EnableWindow(g_flyDown, g_trainer->GetNoclip());
                CheckDlgButton(hwnd, CAN_SAVE, g_trainer->CanSave());
                CheckDlgButton(hwnd, DOORS_PRACTICE, g_trainer->GetRandomDoorsPractice());
                CheckDlgButton(hwnd, INFINITE_CHALLENGE, g_trainer->GetInfiniteChallenge());
                CheckDlgButton(hwnd, OPEN_CONSOLE, g_trainer->GetConsoleOpen());
                CheckDlgButton(hwnd, EP_OVERLAY, g_trainer->GetEPOverlay());
                SetStringText(g_activateGame, L"Switch to game");
                break;
            case ProcStatus::Running:
            {
                // Process was already running, and so were we (this recurs every heartbeat). Enforce settings and apply repeated actions.
                g_trainer->SetNoclip(IsDlgButtonChecked(hwnd, NOCLIP_ENABLED));

                // --- OMNI-DIRECTIONAL CINEMATIC DRONE ENGINE ---
                // The drone runs on its own ~500 Hz thread (DroneThread): moving the camera here, 10 times
                // a second, made it visibly step. The heartbeat only hands it the checkbox and speed, since
                // reading controls from that thread would wait on this one.
                g_droneSpeed = GetWindowFloat(g_noclipSpeed);
                g_droneOn = IsDlgButtonChecked(hwnd, NOCLIP_SMOOTHING) != 0;
                if (g_droneOn && !g_droneThreadRunning.exchange(true)) {
                    std::thread(DroneThread, g_trainer).detach();
                }

                // --- KEYFRAME HOTKEYS (polled via GetAsyncKeyState, same pattern as drone engine) ---
                // The hook-based hotkey system requires the trainer window to be in focus or
                // g_witnessProc->IsForeground() to succeed. GetAsyncKeyState always works.
                // When the trainer window IS focused, the keyboard hook already handles these
                // hotkeys -- skip the poll so one keypress doesn't act twice.
                if (IsDlgButtonChecked(hwnd, NOCLIP_ENABLED) && g_hwnd != GetForegroundWindow()) {
                    static bool s_prevAddKf = false, s_prevRemoveKf = false;
                    static bool s_prevPrevKf = false, s_prevNextKf = false, s_prevPlayPath = false;

                    bool ctrl      = (GetAsyncKeyState(VK_CONTROL)   & 0x8000) != 0;
                    bool addKf     = ctrl && (GetAsyncKeyState(VK_OEM_PLUS)  & 0x8000) != 0;
                    bool removeKf  = ctrl && (GetAsyncKeyState(VK_OEM_MINUS) & 0x8000) != 0;
                    bool prevKf    = ctrl && (GetAsyncKeyState('2')           & 0x8000) != 0;
                    bool nextKf    = ctrl && (GetAsyncKeyState('3')           & 0x8000) != 0;
                    bool playPath  = ctrl && (GetAsyncKeyState('7')           & 0x8000) != 0;

                    if (addKf && !s_prevAddKf) AddKeyframe(g_trainer);

                    if (removeKf && !s_prevRemoveKf) {
                        {
                            std::lock_guard<std::mutex> lock(g_keyframeMutex);
                            if (!g_keyframes.empty()) {
                                int lastIdx = (int)g_keyframes.size() - 1;
                                g_keyframes.pop_back();
                                if (g_currentKeyframeIdx == lastIdx) g_currentKeyframeIdx = lastIdx - 1;
                                if (g_targetKeyframeIdx  == lastIdx) g_targetKeyframeIdx  = -1;
                            }
                        }
                        PostMessage(g_hwnd, KEYFRAME_REFRESH, 0, 0);
                    }

                    if (prevKf && !s_prevPrevKf) StartKeyframeGlide(g_trainer, false);
                    if (nextKf && !s_prevNextKf) StartKeyframeGlide(g_trainer, true);
                    if (playPath && !s_prevPlayPath) StartPathPlayback(g_trainer);

                    s_prevAddKf    = addKf;
                    s_prevRemoveKf = removeKf;
                    s_prevPrevKf   = prevKf;
                    s_prevNextKf   = nextKf;
                    s_prevPlayPath = playPath;
                }

                // --- DOLLY ZOOM HOTKEYS (polled, for the same reasons as the keyframe keys above) ---
                if (IsDlgButtonChecked(hwnd, NOCLIP_ENABLED) && g_hwnd != GetForegroundWindow()) {
                    static bool s_prevMark = false, s_prevDolly = false, s_prevBack = false, s_prevOrbit = false, s_prevLookAt = false;

                    bool ctrl  = (GetAsyncKeyState(VK_CONTROL) & 0x8000) != 0;
                    bool mark  = ctrl && (GetAsyncKeyState('4') & 0x8000) != 0;
                    bool dolly = ctrl && (GetAsyncKeyState('5') & 0x8000) != 0;
                    bool back  = ctrl && (GetAsyncKeyState('6') & 0x8000) != 0;
                    bool orbit = ctrl && (GetAsyncKeyState('8') & 0x8000) != 0;
                    bool lookAt = ctrl && (GetAsyncKeyState('9') & 0x8000) != 0;

                    if (mark  && !s_prevMark)  MarkDollySubject(g_trainer);
                    if (dolly && !s_prevDolly) StartDolly(g_trainer, false);
                    if (back  && !s_prevBack)  StartDolly(g_trainer, true);
                    if (orbit && !s_prevOrbit) ToggleOrbit(g_trainer);
                    if (lookAt && !s_prevLookAt) SetLookAtLock(g_trainer, !IsDlgButtonChecked(hwnd, LOOK_AT_LOCK));

                    s_prevMark  = mark;
                    s_prevDolly = dolly;
                    s_prevBack  = back;
                    s_prevOrbit = orbit;
                    s_prevLookAt = lookAt;
                }
                // Turning noclip off mid-dolly or mid-orbit stops it (the camera can't be moved without noclip).
                if (g_dollyRunning && !IsDlgButtonChecked(hwnd, NOCLIP_ENABLED)) g_dollyCancel = true;
                if (g_orbitRunning && !IsDlgButtonChecked(hwnd, NOCLIP_ENABLED)) g_orbitCancel = true;
                if (g_lookAtOn && !IsDlgButtonChecked(hwnd, NOCLIP_ENABLED)) SetLookAtLock(g_trainer, false);

                // --- CAMERA KEYFRAME GLIDES ---
                // The glide itself runs on its own thread (StartKeyframeGlide). Turning noclip off
                // mid-glide stops it, since the camera can't be moved without noclip.
                if (g_targetKeyframeIdx >= 0 && !IsDlgButtonChecked(hwnd, NOCLIP_ENABLED)) {
                    std::lock_guard<std::mutex> lock(g_keyframeMutex);
                    g_targetKeyframeIdx = -1;
                }

                /* // 1. Read the inputs
                int vkNoclipUp = VK_NUMPAD8;
                int vkNoclipDown = VK_NUMPAD2;
                bool isUpHeld = (SendMessage(g_flyUp, BM_GETSTATE, NULL, NULL) & BST_PUSHED) || (GetAsyncKeyState(vkNoclipUp) & 0x8000);
                bool isDownHeld = (SendMessage(g_flyDown, BM_GETSTATE, NULL, NULL) & BST_PUSHED) || (GetAsyncKeyState(vkNoclipDown) & 0x8000);

                // 2. Determine our TARGET velocity based on keys
                float targetZVelocity = 0.0f;
                float baseSpeed = 0.01f * GetWindowFloat(g_noclipSpeed);

                if (isUpHeld) {
                    targetZVelocity = baseSpeed;
                }
                else if (isDownHeld) {
                    targetZVelocity = -baseSpeed;
                }

                // 3. Keep track of our CURRENT velocity across frames (static keeps it alive)
                static float currentZVelocity = 0.0f;

                // 4. THE LERP: Check our new UI checkbox!
                if (IsDlgButtonChecked(hwnd, NOCLIP_SMOOTHING)) {
                    // If checked, smoothly glide current velocity toward target velocity.
                    // 0.05f is the "Friction/Weight". Lower = heavier drone, Higher = snappier.
                    currentZVelocity += (targetZVelocity - currentZVelocity) * 0.05f;
                }
                else {
                    // If unchecked, start and stop instantly like normal.
                    currentZVelocity = targetZVelocity;
                }

                // 5. Apply the movement
                // We use a tiny threshold (0.0001f) so it stops writing to memory when totally still.
                if (abs(currentZVelocity) > 0.0001f) {
                    auto pos = g_trainer->GetCameraPos();
                    pos[2] += currentZVelocity;
                    pos[2] = CLAMP(pos[2], -10000.0f, 10000.0f);
                    g_trainer->SetCameraPos(pos);
                } */

               

              

                // NOTE: a premature `break;` + closing `}` used to sit here. It ended the
                // Running case early and orphaned the FOV sync, snap-to-panel, and live
                // position-display code below as unreachable dead code. Removed so that code
                // runs every heartbeat again. The case is closed after the display block below.



                // If we are the foreground window, set FOV. Otherwise, read FOV.
                // Guard against 0/negative: a transient failed memory read returns 0, and an
                // empty text box parses as 0 -- neither should ever be pushed into the game.
                // While a dolly zoom, glide or path runs, it owns the FOV: only read it (DOLLY_DONE and
                // MOVE_DONE sync the final value).
                if (g_hwnd == GetForegroundWindow() && !g_dollyRunning && !g_moveOwnsFov) {
                    float fov = GetWindowFloat(g_fovCurrent);
                    if (fov > 0.0f) g_trainer->SetFov(fov);
                } else {
                    float fov = (float)g_trainer->GetFov();
                    if (fov > 0.0f) SetFloatText(g_fovCurrent, fov);
                }

                // Continuously update the 'snap target' if one is selected
                if (IsDlgButtonChecked(hwnd, SNAP_TO_PANEL) && previousPanel != -1) {
                    g_trainer->SnapToPoint(previousPanelStart);
                }

                // Settings which are always sourced from the game, since they are not editable in the trainer.
                // For performance reasons (redrawing text is expensive), these display fields update 10x slower.
                static int64_t update = 0;
                if (++update % 10 == 0) {
                    SetPosAndAngText(g_currentPos, g_trainer->GetCameraPos(), g_trainer->GetCameraAng());
                    SetActivePanel(g_trainer->GetActivePanel());
    #if _DEBUG
                    SetVideoData(g_trainer->GetVideoData());
    #endif
                }
                break;
            } // close the Running case scope (opened at `case ProcStatus::Running: {`)
            } // close switch ((ProcStatus)wParam)
            return 0;
        case KEYFRAME_REFRESH:
            RefreshKeyframeList();
            return 0;
        case DOLLY_STATUS:
        {
            std::wstring text;
            {
                std::lock_guard<std::mutex> lock(g_dollyMutex);
                text = g_dollyStatusText;
            }
            SetStringText(g_dollyStatus, text);
            return 0;
        }
        case ORBIT_STATUS:
        {
            std::wstring text;
            {
                std::lock_guard<std::mutex> lock(g_dollyMutex);
                text = g_orbitStatusText;
            }
            SetStringText(g_orbitStatus, text);
            return 0;
        }
        case DOLLY_DONE:
            // Put the final FOV in the FOV field *before* clearing g_dollyRunning. Otherwise, if this
            // window has focus, the heartbeat's FOV sync would push the stale field value into the game.
            if (g_dollyLastFov > 0.0f) SetFloatText(g_fovCurrent, g_dollyLastFov);
            g_dollyRunning = false;
            return 0;
        case MOVE_DONE:
        {
            // wParam is the glide/path generation that ended. If a newer one has started since, it
            // owns the FOV now, so leave everything alone.
            bool current;
            {
                std::lock_guard<std::mutex> lock(g_keyframeMutex);
                current = (int)wParam == g_glideGeneration;
            }
            if (current) {
                // Final FOV into the field *before* clearing g_moveOwnsFov, as in DOLLY_DONE.
                if (g_moveLastFov > 0.0f) SetFloatText(g_fovCurrent, g_moveLastFov);
                g_moveOwnsFov = false;
            }
            return 0;
        }
        case WM_COMMAND:
            // Save/Load Path open file dialogs, which belong on the UI thread. (The dialogs keep
            // handling messages, so the heartbeat keeps running while they're open.)
            if (HIWORD(wParam) == BN_CLICKED && (LOWORD(wParam) == PATH_SAVE || LOWORD(wParam) == PATH_LOAD)) {
                static bool s_dialogOpen = false; // a hotkey could arrive while a dialog is already open
                if (!s_dialogOpen) {
                    s_dialogOpen = true;
                    if (LOWORD(wParam) == PATH_SAVE) SaveCameraPath();
                    else                             LoadCameraPath();
                    s_dialogOpen = false;
                }
                return 0;
            }
            break; // LOWORD(wParam) contains the actual command, handled below
        default:
            return DefWindowProc(hwnd, message, wParam, lParam);
    }

    // All commands should execute on a background thread, to avoid hanging the UI.
    std::thread t([trainer = g_trainer, wParam] {
#pragma warning (disable: 4101)
        void* g_trainer; // This thread must hold a local reference to g_trainer, to avoid it being freed while the thread is running.
        SetCurrentThreadName(L"Command Helper");
        if (!trainer || !trainer->HeartbeatActive()) return; // We are shutting down, do not process any actions

        if (HIWORD(wParam) == 0x400) return; // Message was not triggered by the user.
        WORD command = LOWORD(wParam);
        if (command == INFINITE_CHALLENGE)      trainer->SetInfiniteChallenge(ToggleOptionAndReturnNewState(INFINITE_CHALLENGE));
        else if (command == DOORS_PRACTICE)     trainer->SetRandomDoorsPractice(ToggleOptionAndReturnNewState(DOORS_PRACTICE));
        else if (command == OPEN_CONSOLE)       trainer->SetConsoleOpen(ToggleOptionAndReturnNewState(OPEN_CONSOLE));
        else if (command == EP_OVERLAY)         trainer->SetEPOverlay(ToggleOptionAndReturnNewState(EP_OVERLAY));
        else if (command == CLAMP_AIM)          trainer->ClampAimingPhi(ToggleOptionAndReturnNewState(CLAMP_AIM));
        else if (command == NOCLIP_SMOOTHING)   ToggleOptionAndReturnNewState(NOCLIP_SMOOTHING); // read each heartbeat by the drone engine
        else if (command == NOCLIP_ENABLED) {
            // Fix up the player position when exiting noclip
            if (IsDlgButtonChecked(g_hwnd, NOCLIP_ENABLED)) {
                // The player position is from the feet, not the eyes, so we have to adjust slightly.
                auto playerPos = trainer->GetCameraPos();
                playerPos[2] -= 1.69f;
                trainer->SetPlayerPos(playerPos);
            }
            trainer->SetNoclip(ToggleOptionAndReturnNewState(NOCLIP_ENABLED));
            EnableWindow(g_flyUp, IsDlgButtonChecked(g_hwnd, NOCLIP_ENABLED));
            EnableWindow(g_flyDown, IsDlgButtonChecked(g_hwnd, NOCLIP_ENABLED));
        } else if (command == CAN_SAVE) {
            if (IsDlgButtonChecked(g_hwnd, CAN_SAVE)) {
                // If the game is running, request one last save before disabling saving
                if (trainer) {
                    EnableWindow(g_canSave, false); // This can take a little while, prevent accidental re-clicks by disabling the checkbox.
                    bool saved = trainer->SaveCampaign();
                    EnableWindow(g_canSave, true);
                    if (!saved) return; // If we failed to save after the timeout, don't toggle the checkbox.
                }
            }
            trainer->SetCanSave(ToggleOptionAndReturnNewState(CAN_SAVE));
        } else if (command == ACTIVATE_GAME) {
            if (GetWindowString(g_activateGame) == L"Launch game") LaunchSteamGame(210970);
            else g_witnessProc->BringToFront();
        } else if (command == OPEN_SAVES) {
            PWSTR outPath;
            SHGetKnownFolderPath(FOLDERID_RoamingAppData, SHGFP_TYPE_CURRENT, NULL, &outPath);
            std::wstring savesFolder = outPath;
            CoTaskMemFree(outPath);
            savesFolder += L"\\The Witness";
            ShellExecute(NULL, L"open", savesFolder.c_str(), NULL, NULL, SW_SHOWDEFAULT);
        } else if (command == OPEN_KEYBINDS) {
            std::wstring hotkeyFile = Hotkeys::Get()->GetHotkeyFilePath();
            ShellExecute(NULL, L"open", hotkeyFile.c_str(), NULL, NULL, SW_SHOWDEFAULT);
        } else if (command == SNAP_TO_PANEL) {
            if (HIWORD(wParam) == STN_CLICKED && IsWindowEnabled(g_snapToPanel)) {
                bool enabled = IsDlgButtonChecked(g_hwnd, SNAP_TO_PANEL);
                CheckDlgButton(g_hwnd, SNAP_TO_PANEL, !enabled);
            }
        } else if (command == NOCLIP_UP) {
            PostMessage(g_flyUp, BM_SETSTATE, true, NULL);
        } else if (command == NOCLIP_DOWN) {
            PostMessage(g_flyDown, BM_SETSTATE, true, NULL);
        } else if (command == KEY_RELEASED) {
            PostMessage(g_flyUp, BM_SETSTATE, false, NULL);
            PostMessage(g_flyDown, BM_SETSTATE, false, NULL);
        }

        if (command == NOCLIP_SPEED)         trainer->SetNoclipSpeed(GetWindowFloat(g_noclipSpeed));
        else if (command == FOV_CURRENT)     {} // Because we constantly update FOV, we should not respond to this command here.
        else if (command == SPRINT_SPEED)    trainer->SetSprintSpeed(GetWindowFloat(g_sprintSpeed));
        else if (command == SHOW_PANELS)     trainer->ShowMissingPanels();
        else if (command == SHOW_NEARBY)     trainer->ShowNearbyEntities();
        else if (command == EXPORT)          trainer->ExportEntities();
        else if (command == DISTANCE_GATING) trainer->DisableDistanceGating();
        else if (command == OPEN_DOOR)       trainer->OpenNearbyDoors();
        else if (command == SAVE_POS) {
            g_savedCameraPos = trainer->GetCameraPos();
            g_savedCameraAng = trainer->GetCameraAng();
            SetPosAndAngText(g_savedPos, g_savedCameraPos, g_savedCameraAng);
        } else if (command == LOAD_POS) {
            if (g_savedCameraPos[0] != 0 || g_savedCameraPos[1] != 0 || g_savedCameraPos[2] != 0) { // Prevent TP to origin (i.e. if the user hasn't set a position yet)
                trainer->SetCameraPos(g_savedCameraPos);
                trainer->SetCameraAng(g_savedCameraAng);

                // The player position is from the feet, not the eyes, so we have to adjust slightly.
                auto playerPos = g_savedCameraPos;
                playerPos[2] -= 1.69f;
                trainer->SetPlayerPos(playerPos);
                SetPosAndAngText(g_currentPos, g_savedCameraPos, g_savedCameraAng);
            }
        } else if (command == KEYFRAME_ADD) {
            if (!IsDlgButtonChecked(g_hwnd, NOCLIP_ENABLED)) return;
            AddKeyframe(trainer);
        } else if (command == KEYFRAME_REMOVE) {
            {
                std::lock_guard<std::mutex> lock(g_keyframeMutex);
                if (!g_keyframes.empty()) {
                    int lastIdx = (int)g_keyframes.size() - 1;
                    g_keyframes.pop_back();
                    if (g_currentKeyframeIdx == lastIdx) g_currentKeyframeIdx = lastIdx - 1;
                    if (g_targetKeyframeIdx == lastIdx) g_targetKeyframeIdx = -1;
                }
            }
            PostMessage(g_hwnd, KEYFRAME_REFRESH, 0, 0);
        } else if (command == KEYFRAME_REMOVE_SEL) {
            int sel = (int)SendMessage(g_keyframeList, LB_GETCURSEL, 0, 0);
            if (sel != LB_ERR) {
                {
                    std::lock_guard<std::mutex> lock(g_keyframeMutex);
                    if (sel < (int)g_keyframes.size()) {
                        g_keyframes.erase(g_keyframes.begin() + sel);
                        if (g_currentKeyframeIdx == sel) g_currentKeyframeIdx = -1;
                        else if (g_currentKeyframeIdx > sel) g_currentKeyframeIdx--;
                        if (g_targetKeyframeIdx == sel) g_targetKeyframeIdx = -1;
                        else if (g_targetKeyframeIdx > sel) g_targetKeyframeIdx--;
                    }
                }
                PostMessage(g_hwnd, KEYFRAME_REFRESH, 0, 0);
            }
        } else if (command == KEYFRAME_PREV) {
            StartKeyframeGlide(trainer, false);
        } else if (command == KEYFRAME_NEXT) {
            StartKeyframeGlide(trainer, true);
        } else if (command == ORBIT_START) {
            ToggleOrbit(trainer);
        } else if (command == LOOK_AT_LOCK) {
            SetLookAtLock(trainer, !IsDlgButtonChecked(g_hwnd, LOOK_AT_LOCK));
        } else if (command == ORBIT_SPEED) {
            // Read when each orbit starts; no action needed here.
        } else if (command == PATH_PLAY) {
            StartPathPlayback(trainer);
        } else if (command == PATH_CURVED) {
            ToggleOptionAndReturnNewState(PATH_CURVED); // read when each path starts
        } else if (command == PATH_SECONDS) {
            // Read when each path starts; no action needed here.
        } else if (command == EASING_SPEED) {
            // Read when each glide starts; no action needed here.
        } else if (command == KEYFRAME_LIST) {
            // Listbox selection change notification; no action needed.
        } else if (command == DOLLY_MARK) {
            MarkDollySubject(trainer);
        } else if (command == DOLLY_START) {
            StartDolly(trainer, false);
        } else if (command == DOLLY_BACK) {
            StartDolly(trainer, true);
        }
    });
    t.detach();

    return DefWindowProc(hwnd, message, wParam, lParam);
}

LRESULT CALLBACK KeyboardAndMouseProc(int nCode, WPARAM wParam, LPARAM lParam) {
    if (nCode == HC_ACTION) {
        // Only steal hotkeys when we (or the game) are the active window.
        auto foreground = GetForegroundWindow();
        if (g_hwnd == foreground || g_witnessProc->IsForeground()) {
            int64_t found = Hotkeys::Get()->CheckMatchingHotkey(wParam, lParam);
            if (found) {
                PostMessage(g_hwnd, WM_COMMAND, found, NULL);

                // If this command is a keydown, do not send it to the game in case it overlaps with the user's keybinds.
                if (found != KEY_RELEASED) return -1;
            }
        }
    }
    return CallNextHookEx(NULL, nCode, wParam, lParam);
}

HWND CreateTooltip(HWND target, LPCWSTR hoverText) {
    HWND tooltip = CreateWindow(TOOLTIPS_CLASS, NULL,
        WS_POPUP | TTS_ALWAYSTIP,
        CW_USEDEFAULT, CW_USEDEFAULT, CW_USEDEFAULT, CW_USEDEFAULT,
        target, NULL, g_hInstance, NULL);

    // Note that this requires Common Controls 6.0.0.0 to work -- see manifest settings.
    TOOLINFO toolInfo;
    toolInfo.cbSize = sizeof(toolInfo);
    toolInfo.hwnd = g_hwnd;
    toolInfo.uFlags = TTF_IDISHWND | TTF_SUBCLASS;
    toolInfo.uId = (UINT_PTR)target;
    toolInfo.lpszText = const_cast<wchar_t*>(hoverText);
    SendMessage(tooltip, TTM_ADDTOOL, 0, (LPARAM)&toolInfo);
    return tooltip;
}

HWND CreateLabel(int x, int y, int width, int height, LPCWSTR text = L"", __int64 message = 0) {
    return CreateWindow(L"STATIC", text,
        WS_TABSTOP | WS_VISIBLE | WS_CHILD | SS_LEFT | SS_NOTIFY,
        x, y, width, height,
        g_hwnd, (HMENU)message, g_hInstance, NULL);
}

HWND CreateLabel(int x, int y, int width, LPCWSTR text, __int64 message = 0) {
    return CreateLabel(x, y, width, 16, text, message);
}

HWND CreateButton(int x, int& y, int width, LPCWSTR text, __int64 message, LPCSTR hotkeyName) {
    HWND button = CreateWindow(L"BUTTON", text,
        WS_TABSTOP | WS_VISIBLE | WS_CHILD | BS_PUSHBUTTON,
        x, y, width, 26,
        g_hwnd, (HMENU)message, g_hInstance, NULL);
    y += 30;

    Hotkeys::Get()->RegisterHotkey(hotkeyName, message);
    std::wstring hoverText = Hotkeys::Get()->GetHoverText(hotkeyName);
    CreateTooltip(button, hoverText.c_str());

    return button;
}

HWND CreateCheckbox(int x, int& y, __int64 message, const std::wstring& hoverText) {
    HWND checkbox = CreateWindow(L"BUTTON", NULL,
        WS_VISIBLE | WS_CHILD | BS_CHECKBOX,
        x, y + 2, 12, 12,
        g_hwnd, (HMENU)message, g_hInstance, NULL);
    y += 20;
    CreateTooltip(checkbox, hoverText.c_str());
    return checkbox;
}

// The same arguments as Button.
std::pair<HWND, HWND> CreateLabelAndCheckbox(int x, int& y, int width, LPCWSTR text, __int64 message, LPCSTR hotkeyName) {
    // We need a distinct message (HMENU) for the label so that when we call CheckDlgButton it targets the checkbox, not the label.
    // However, we only use the low word (bottom 2 bytes) for logic, so we can safely modify the high word to make it distinct.
    auto label = CreateLabel(x + 20, y, width, text, message + 0x10000);

    Hotkeys::Get()->RegisterHotkey(hotkeyName, message);
    std::wstring hoverText = Hotkeys::Get()->GetHoverText(hotkeyName);
    CreateTooltip(label, hoverText.c_str());

    auto checkbox = CreateCheckbox(x, y, message, hoverText);
    return {label, checkbox};
}

HWND CreateText(int x, int& y, int width, LPCWSTR defaultText = L"", __int64 message = NULL) {
    HWND text = CreateWindow(MSFTEDIT_CLASS, defaultText,
        WS_TABSTOP | WS_VISIBLE | WS_CHILD | WS_BORDER,
        x, y, width, 26,
        g_hwnd, (HMENU)message, g_hInstance, NULL);
    y += 30;
    return text;
}

HWND CreateDropdown(int& x, int y, int width, const std::vector<std::wstring>& options, __int64 message) {
    HWND hwnd = CreateWindow(WC_COMBOBOX, L"",
        CBS_DROPDOWNLIST | CBS_HASSTRINGS | WS_CHILD | WS_OVERLAPPED | WS_VISIBLE | WS_VSCROLL,
        x, y, width - 5, 100,
        g_hwnd, (HMENU)message, g_hInstance, NULL);

    for (const auto& option : options) {
        SendMessage(hwnd, CB_ADDSTRING, NULL, (LPARAM)option.data());
    }
    SendMessage(hwnd, CB_SETCURSEL, (WPARAM)0, NULL);

    x += width;
    return hwnd;
}

// Builds every control on a two-column grid and returns the client-area size needed to fit them,
// so the window can be sized to its contents instead of hand-tuned dimensions.
// Row heights come from the helpers: buttons and text fields are 26px tall on a 30px pitch,
// checkbox rows are on a 20px pitch.
SIZE CreateComponents() {
    constexpr int kMargin     = 10;  // outer margin on all four sides
    constexpr int kColWidth   = 230; // width of each column
    constexpr int kGutter     = 30;  // space between the two columns
    constexpr int kSectionGap = 10;  // extra space between groups of related controls
    constexpr int kButtonGap  = 10;  // space between side-by-side buttons
    constexpr int kHalfWidth  = (kColWidth - kButtonGap) / 2; // two buttons sharing a row
    constexpr int kFieldX     = 95;  // a text field's offset from its row label
    constexpr int kListHeight = 110; // keyframe list (shorter since the camera path rows, so the window fits a 1080p-tall screen)

    // ---------------- Column 1 ----------------
    int x = kMargin;
    int y = kMargin;

    CreateLabelAndCheckbox(x, y, kColWidth - 20, L"Noclip Enabled", NOCLIP_ENABLED, "noclip_enabled");
    CreateLabelAndCheckbox(x, y, kColWidth - 20, L"Cinematic Z-Smoothing", NOCLIP_SMOOTHING, "cinematic_smoothing");
    y += 4; // breathing room between the checkbox rows and the button row

    g_flyUp = CreateButton(x, y, kHalfWidth, L"Fly up", NOCLIP_UP, "fly_up");
    EnableWindow(g_flyUp, false);
    y -= 30; // same row
    g_flyDown = CreateButton(x + kHalfWidth + kButtonGap, y, kHalfWidth, L"Fly down", NOCLIP_DOWN, "fly_down");
    EnableWindow(g_flyDown, false);
    y += kSectionGap;

    CreateLabel(x, y + 5, kFieldX, L"Noclip Speed");
    g_noclipSpeed = CreateText(x + kFieldX, y, kColWidth - kFieldX, L"10", NOCLIP_SPEED);

    CreateLabel(x, y + 5, kFieldX, L"Sprint Speed");
    g_sprintSpeed = CreateText(x + kFieldX, y, kColWidth - kFieldX, L"2", SPRINT_SPEED);

    CreateLabel(x, y + 5, kFieldX, L"Field of View");
    g_fovCurrent = CreateText(x + kFieldX, y, kColWidth - kFieldX, L"100", FOV_CURRENT);
    y += kSectionGap;

    auto [_, canSave] = CreateLabelAndCheckbox(x, y, kColWidth - 20, L"Can save the game", CAN_SAVE, "can_save_game");
    g_canSave = canSave;
    CheckDlgButton(g_hwnd, CAN_SAVE, true);

    CreateLabelAndCheckbox(x, y, kColWidth - 20, L"Random Doors Practice", DOORS_PRACTICE, "doors_practice");
    CreateLabelAndCheckbox(x, y, kColWidth - 20, L"Disable Challenge time limit", INFINITE_CHALLENGE, "challenge_timer");
    CreateLabelAndCheckbox(x, y, kColWidth - 20, L"Open the Console", OPEN_CONSOLE, "open_console");
    CreateLabelAndCheckbox(x, y, kColWidth - 20, L"Show Entity Solvability", EP_OVERLAY, "ep_overlay");
    CreateLabelAndCheckbox(x, y, kColWidth - 20, L"Enable vertical aim limit", CLAMP_AIM, "clamp_aim");
    CheckDlgButton(g_hwnd, CLAMP_AIM, true);
    y += kSectionGap;

    CreateButton(x, y, kHalfWidth, L"Save Position", SAVE_POS, "save_position");
    y -= 30; // same row
    CreateButton(x + kHalfWidth + kButtonGap, y, kHalfWidth, L"Load Position", LOAD_POS, "load_position");
    g_currentPos = CreateLabel(x + 5,                           y, kHalfWidth - 5, 80);
    g_savedPos   = CreateLabel(x + kHalfWidth + kButtonGap + 5, y, kHalfWidth - 5, 80);
    SetPosAndAngText(g_currentPos, { 0.0f, 0.0f, 0.0f }, { 0.0f, 0.0f });
    SetPosAndAngText(g_savedPos,   { 0.0f, 0.0f, 0.0f }, { 0.0f, 0.0f });
    y += 80;

    // --- LOOK-AT LOCK and ORBIT ---
    // Both use the subject marked in the Dolly Zoom section. They live in this column because the
    // second column is already as tall as the window can be on a 1080p-tall screen. The Look-at Lock
    // checkbox doubles as this group's heading, to save a row (SetLookAtLock).
    y += kSectionGap;
    CreateLabelAndCheckbox(x, y, kColWidth - 20, L"Look-at Lock on subject", LOOK_AT_LOCK, "look_at_lock");
    y += 2; // same 22px pitch the old heading row had
    CreateLabel(x, y + 5, kFieldX, L"Degrees/sec");
    g_orbitSpeed = CreateText(x + kFieldX, y, kColWidth - kFieldX, L"10", ORBIT_SPEED);
    // The status sits beside the button, lined up with the field above, to save a row (the window is
    // at its height limit). Its messages are kept short to fit in that space.
    CreateButton(x, y, kFieldX - 5, L"Orbit / Stop", ORBIT_START, "orbit_subject");
    g_orbitStatus = CreateLabel(x + kFieldX, y - 30 + 5, kColWidth - kFieldX, L"Negative = reverse");

    // --- HOTKEY QUICK REFERENCE ---
    // The drone and in-game keyframe keys are polled directly in the heartbeat (not read from
    // keybinds.txt), so they're fixed. If those keys change in the heartbeat, update them here too.
    y += kSectionGap;
    constexpr int kRefLine   = 16; // one line of label text
    constexpr int kRefIndent = 8;  // key column sits slightly in from its group header
    auto refHeader = [&](LPCWSTR text) {
        CreateLabel(x, y, kColWidth, text);
        y += kRefLine;
    };
    auto refRow = [&](LPCWSTR keys, LPCWSTR action) {
        CreateLabel(x + kRefIndent, y, kFieldX - kRefIndent, keys);
        CreateLabel(x + kFieldX, y, kColWidth - kFieldX, action); // lines up with the text fields above
        y += kRefLine;
    };
    refHeader(L"Drone keys (Z-Smoothing on):");
    refRow(L"I / K",      L"Forward / back");
    refRow(L"J / L",      L"Strafe left / right");
    refRow(L"Num 8 / 2",  L"Up / down");
    y += 3; // separate the groups (kept small: the window is at its height limit)
    refHeader(L"Keyframe keys (noclip on):");
    refRow(L"Ctrl + =",   L"Add keyframe");
    refRow(L"Ctrl + -",   L"Remove last");
    refRow(L"Ctrl + 2 / 3", L"Previous / next");
    refRow(L"Ctrl + 7",   L"Play path / stop");
    y += 3;
    refHeader(L"Subject keys (noclip on):");
    refRow(L"Ctrl + 4",   L"Mark subject");
    refRow(L"Ctrl + 5",   L"Dolly / stop");
    refRow(L"Ctrl + 6",   L"Dolly back / stop");
    refRow(L"Ctrl + 8",   L"Orbit / stop");
    refRow(L"Ctrl + 9",   L"Look-at lock on / off");

#if _DEBUG
    y += kSectionGap;
    g_videoData = CreateLabel(x, y, kColWidth, 100);
    y += 100;
#endif
    const int column1Bottom = y;

    // ---------------- Column 2 ----------------
    x = kMargin + kColWidth + kGutter;
    y = kMargin;

    g_activateGame = CreateButton(x, y, kColWidth, L"Launch game", ACTIVATE_GAME, "launch_game");
    CreateButton(x, y, kColWidth, L"Open save folder", OPEN_SAVES, "open_save_folder");
    CreateButton(x, y, kColWidth, L"Open keybinds file", OPEN_KEYBINDS, "open_keybinds");
    y += kSectionGap;

    g_activePanel = CreateLabel(x, y, kColWidth, L"No active entity");
    y += 20;
    g_panelDist = CreateLabel(x, y, kColWidth, L"");
    y += 20;
    g_panelName = CreateLabel(x, y, kColWidth, L"");
    y += 20;
    g_panelState = CreateLabel(x, y, kColWidth, L"");
    y += 20;

    std::tie(g_snapToLabel, g_snapToPanel) = CreateLabelAndCheckbox(x, y, kColWidth - 20, L"Lock view to entity", SNAP_TO_PANEL, "snap_to_panel");
    EnableWindow(g_snapToLabel, false);
    EnableWindow(g_snapToPanel, false);
    y += kSectionGap;

    CreateButton(x, y, kColWidth, L"Show unsolved panels", SHOW_PANELS, "show_unsolved");
    CreateButton(x, y, kColWidth, L"Disable distance gating", DISTANCE_GATING, "distance_gating");
    CreateButton(x, y, kColWidth, L"Open nearby doors", OPEN_DOOR, "open_doors");

    // Required to 'unselect' any hold-based keybinds
    Hotkeys::Get()->RegisterHotkey("key_released", KEY_RELEASED);

    // --- CAMERA KEYFRAME SEQUENCER ---
    // Note: non-ASCII characters in string literals must be written as escapes like \x00AB. MSVC
    // reads these source files as ANSI, so a literal UTF-8 character turns into garbage on screen.
    y += kSectionGap;
    CreateLabel(x, y, kColWidth, L"Camera Keyframes:");
    y += 22;

    CreateLabel(x, y + 5, kFieldX, L"Easing Speed");
    g_easingSpeed = CreateText(x + kFieldX, y, kColWidth - kFieldX, L"1.0", EASING_SPEED);

    // + Add | << Prev | Next >>  -- three buttons across the column
    constexpr int kThirdGap   = 5;
    constexpr int kThirdWidth = (kColWidth - 2 * kThirdGap) / 3;
    CreateButton(x, y, kThirdWidth, L"+ Add", KEYFRAME_ADD, "keyframe_add");
    y -= 30; // same row
    CreateButton(x + (kThirdWidth + kThirdGap), y, kThirdWidth, L"\x00AB Prev", KEYFRAME_PREV, "keyframe_prev");
    y -= 30; // same row
    CreateButton(x + 2 * (kThirdWidth + kThirdGap), y, kColWidth - 2 * (kThirdWidth + kThirdGap), L"Next \x00BB", KEYFRAME_NEXT, "keyframe_next");

    // Scrollable keyframe list. WS_BORDER keeps it visible even while it's empty.
    g_keyframeList = CreateWindow(L"LISTBOX", NULL,
        WS_CHILD | WS_VISIBLE | WS_BORDER | WS_VSCROLL | LBS_NOTIFY | LBS_NOINTEGRALHEIGHT,
        x, y, kColWidth, kListHeight,
        g_hwnd, (HMENU)KEYFRAME_LIST, g_hInstance, NULL);
    y += kListHeight + 4;

    // Two buttons sized to their labels ("Remove Selected" is longer), with the same 5px gap as the
    // + Add / Prev / Next row above so the keyframe section reads as one block.
    constexpr int kRemoveLastWidth = 100;
    constexpr int kRemoveSelWidth  = kColWidth - kThirdGap - kRemoveLastWidth;
    CreateButton(x, y, kRemoveSelWidth, L"Remove Selected", KEYFRAME_REMOVE_SEL, "keyframe_remove_selected");
    y -= 30; // same row
    CreateButton(x + kRemoveSelWidth + kThirdGap, y, kRemoveLastWidth, L"Remove Last", KEYFRAME_REMOVE, "keyframe_remove");

    // --- CAMERA PATH: play all keyframes as one move, and save/load keyframe sets ---
    CreateLabel(x, y + 5, kFieldX, L"Path Seconds");
    g_pathSeconds = CreateText(x + kFieldX, y, kColWidth - kFieldX, L"10", PATH_SECONDS);

    // Play Path | [ ] Curved path -- the checkbox row is centered on the button's height.
    CreateButton(x, y, kHalfWidth, L"Play Path", PATH_PLAY, "path_play");
    {
        int checkY = y - 30 + 5;
        CreateLabelAndCheckbox(x + kHalfWidth + kButtonGap, checkY, kHalfWidth - 20, L"Curved path", PATH_CURVED, "path_curved");
        CheckDlgButton(g_hwnd, PATH_CURVED, true); // on by default (the user's preference)
    }

    CreateButton(x, y, kHalfWidth, L"Save Path...", PATH_SAVE, "path_save");
    y -= 30; // same row
    CreateButton(x + kHalfWidth + kButtonGap, y, kHalfWidth, L"Load Path...", PATH_LOAD, "path_load");

    // --- DOLLY ZOOM ---
    y += kSectionGap;
    CreateLabel(x, y, kColWidth, L"Dolly Zoom:");
    y += 22;

    CreateLabel(x, y + 5, kFieldX, L"End FOV");
    g_dollyEndFov = CreateText(x + kFieldX, y, kColWidth - kFieldX, L"40", DOLLY_END_FOV);
    CreateLabel(x, y + 5, kFieldX, L"Seconds");
    g_dollySeconds = CreateText(x + kFieldX, y, kColWidth - kFieldX, L"4", DOLLY_SECONDS);

    // Mark Subject | Dolly | Back -- "Mark Subject" is sized like "Remove Last" so its label fits,
    // and the two short buttons split the rest, with the same 5px gaps as the keyframe rows.
    constexpr int kMarkWidth  = 100;
    constexpr int kDollyWidth = (kColWidth - kMarkWidth - 2 * kThirdGap) / 2;
    CreateButton(x, y, kMarkWidth, L"Mark Subject", DOLLY_MARK, "dolly_mark_subject");
    y -= 30; // same row
    CreateButton(x + kMarkWidth + kThirdGap, y, kDollyWidth, L"Dolly", DOLLY_START, "dolly_zoom");
    y -= 30; // same row
    CreateButton(x + kMarkWidth + kDollyWidth + 2 * kThirdGap, y, kColWidth - kMarkWidth - kDollyWidth - 2 * kThirdGap, L"Back", DOLLY_BACK, "dolly_back");

    g_dollyStatus = CreateLabel(x, y, kColWidth, L"Mark a subject to begin");
    y += 20;

#ifdef _DEBUG
    y += kSectionGap;
    CreateButton(x, y, kColWidth, L"Show nearby entities", SHOW_NEARBY, "show_nearby");
    CreateButton(x, y, kColWidth, L"Export all entities", EXPORT, "export_entities");
#endif
    const int column2Bottom = y;

    // CreateButton/CreateText leave y 4px below their control (30px pitch, 26px control), so the
    // bottom margin is slightly smaller than kMargin to keep the visual margin equal on all sides.
    const int contentBottom = column1Bottom > column2Bottom ? column1Bottom : column2Bottom;
    return { kMargin + kColWidth + kGutter + kColWidth + kMargin, contentBottom + kMargin - 4 };
}

int APIENTRY wWinMain(_In_ HINSTANCE hInstance, _In_opt_ HINSTANCE hPrevInstance, _In_ LPWSTR lpCmdLine, _In_ int nCmdShow) {
    HRESULT hr = CoInitializeEx(NULL, COINIT_APARTMENTTHREADED);
    if (FAILED(hr)) return hr;
    LoadLibrary(L"Msftedit.dll");

    // Callstack reconstruction is now operated via cli (and then reads from clipboard).
    // This is a bit more portable than pasting into a textbox, since not all trainers have a suitable textbox.
    if (wcsncmp(L"-callstack", lpCmdLine, 11) == 0) {
        if (IsClipboardFormatAvailable(CF_UNICODETEXT) && OpenClipboard(g_hwnd)) {
            HGLOBAL hglb = GetClipboardData(CF_UNICODETEXT);
            WCHAR *data = (WCHAR*)GlobalLock(hglb);
            std::wstring clipboardContents(data, data + GlobalSize(hglb));
            RegenerateCallstack(clipboardContents);
            GlobalUnlock(hglb);
            CloseClipboard();
        }
    }

    WNDCLASS wndClass = {
        CS_HREDRAW | CS_VREDRAW,
        WndProc,
        0,
        0,
        hInstance,
        NULL,
        NULL,
        NULL,
        WINDOW_CLASS,
        WINDOW_CLASS,
    };
    RegisterClass(&wndClass);

    // Create the window hidden, lay out the controls, then size the window to fit them exactly.
    // (Overlapped windows always get a caption, so WS_CAPTION here just makes AdjustWindowRect accurate.)
    const DWORD windowStyle = WS_CAPTION | WS_SYSMENU | WS_MINIMIZEBOX;
    g_hwnd = CreateWindow(WINDOW_CLASS, WINDOW_TITLE, windowStyle,
        CW_USEDEFAULT, CW_USEDEFAULT, CW_USEDEFAULT, CW_USEDEFAULT,
        nullptr, nullptr, hInstance, nullptr);
    g_hInstance = hInstance;

    SIZE clientSize = CreateComponents();
    RECT frame = { 0, 0, clientSize.cx, clientSize.cy };
    AdjustWindowRect(&frame, windowStyle, FALSE);
    const int windowWidth  = frame.right - frame.left;
    const int windowHeight = frame.bottom - frame.top;

    // Place it near the right edge of the screen, as before.
    RECT desktop;
    GetClientRect(GetDesktopWindow(), &desktop);
    SetWindowPos(g_hwnd, nullptr, desktop.right - windowWidth - 50, 200, windowWidth, windowHeight, SWP_NOZORDER);
    ShowWindow(g_hwnd, nCmdShow);
    UpdateWindow(g_hwnd);

    Hotkeys::Get()->SanityCheckHotkeys();

    g_witnessProc = std::make_shared<Memory>(L"witness64_d3d11.exe", L"witness64_d3d11.exe");
    g_trainer = std::make_shared<Trainer>(g_witnessProc);
    g_trainer->StartHeartbeat(g_hwnd, HEARTBEAT);
#ifndef _DEBUG
    // Don't hook in debug mode. While debugging, we are paused (and thus cannot run the hook). So, we will timeout on every hook call!
    HHOOK hooks[2] = {
        SetWindowsHookExW(WH_KEYBOARD_LL, KeyboardAndMouseProc, hInstance, NULL),
        SetWindowsHookExW(WH_MOUSE_LL, KeyboardAndMouseProc, hInstance, NULL),
    };
#endif

    MSG msg;
    while (GetMessage(&msg, nullptr, 0, 0)) {
        TranslateMessage(&msg);
        DispatchMessage(&msg);
    }

#ifndef _DEBUG
    for (const auto& hook : hooks) UnhookWindowsHookEx(hook);
#endif

    CoUninitialize();
    return (int)msg.wParam;
}