[Setup]
AppId={{E20EDE60-0248-4D66-B4D4-97ACF4991AB5}
AppName=Guidance
AppVersion={#AppVersion}
AppPublisher=Guidance contributors
AppPublisherURL=https://github.com/serial2007/Guidance
AppUpdatesURL=https://github.com/serial2007/Guidance/releases/latest
VersionInfoVersion={#AppVersion}.0
DefaultDirName={localappdata}\Programs\Guidance
PrivilegesRequired=lowest
ArchitecturesAllowed=x64compatible
ArchitecturesInstallIn64BitMode=x64compatible
DisableProgramGroupPage=yes
DisableDirPage=auto
UsePreviousAppDir=yes
UsePreviousTasks=yes
CloseApplications=yes
RestartApplications=no
UninstallDisplayIcon={app}\Guidance.exe
SetupIconFile=..\..\resources\icons\breeze\kwrite.ico
OutputBaseFilename=Guidance-Setup-x64
Compression=lzma2/fast
SolidCompression=yes
WizardStyle=modern
ChangesAssociations=yes

[Languages]
Name: "english"; MessagesFile: "compiler:Default.isl"
Name: "chinesesimplified"; MessagesFile: "compiler:Default.isl,Chinese.isl"

[Tasks]
Name: "desktopicon"; Description: "{cm:CreateDesktopIcon}"; Flags: unchecked

[Files]
Source: "{#Payload}\*"; DestDir: "{app}"; Flags: ignoreversion recursesubdirs

[Icons]
Name: "{userprograms}\Guidance"; Filename: "{app}\Guidance.exe"; WorkingDir: "{app}"
Name: "{userdesktop}\Guidance"; Filename: "{app}\Guidance.exe"; WorkingDir: "{app}"; Tasks: desktopicon

[Registry]
; Register as a candidate for the current user. Never write UserChoice or
; the default value of an extension shared with other editors.
Root: HKCU; Subkey: "Software\RegisteredApplications"; ValueType: string; ValueName: "Guidance"; ValueData: "Software\Guidance\Capabilities"; Flags: uninsdeletevalue
Root: HKCU; Subkey: "Software\Guidance\Capabilities"; ValueType: string; ValueName: "ApplicationName"; ValueData: "Guidance"; Flags: uninsdeletekey
Root: HKCU; Subkey: "Software\Guidance\Capabilities"; ValueType: string; ValueName: "ApplicationDescription"; ValueData: "{cm:AppDescription}"
Root: HKCU; Subkey: "Software\Guidance\Capabilities"; ValueType: string; ValueName: "ApplicationIcon"; ValueData: "{app}\Guidance.exe,0"
Root: HKCU; Subkey: "Software\Classes\Applications\Guidance.exe"; ValueType: string; ValueName: "FriendlyAppName"; ValueData: "Guidance"; Flags: uninsdeletekey
Root: HKCU; Subkey: "Software\Classes\Applications\Guidance.exe\shell\open\command"; ValueType: string; ValueData: """{app}\Guidance.exe"" ""%1"""
Root: HKCU; Subkey: "Software\Classes\Guidance.Markdown"; ValueType: string; ValueData: "Guidance Markdown"; Flags: uninsdeletekey
Root: HKCU; Subkey: "Software\Classes\Guidance.Markdown\DefaultIcon"; ValueType: string; ValueData: "{app}\Guidance.exe,0"
Root: HKCU; Subkey: "Software\Classes\Guidance.Markdown\shell\open\command"; ValueType: string; ValueData: """{app}\Guidance.exe"" ""%1"""
Root: HKCU; Subkey: "Software\Classes\Guidance.Text"; ValueType: string; ValueData: "{cm:TextDocument}"; Flags: uninsdeletekey
Root: HKCU; Subkey: "Software\Classes\Guidance.Text\DefaultIcon"; ValueType: string; ValueData: "{app}\Guidance.exe,0"
Root: HKCU; Subkey: "Software\Classes\Guidance.Text\shell\open\command"; ValueType: string; ValueData: """{app}\Guidance.exe"" ""%1"""

#dim Extensions[9] {".md", ".markdown", ".mdown", ".mkd", ".mkdn", ".mdwn", ".txt", ".text", ".log"}
#define Index
#sub RegisterExtension
  #define Ext Extensions[Index]
  #define ProgId Index < 6 ? "Guidance.Markdown" : "Guidance.Text"
Root: HKCU; Subkey: "Software\Classes\{#Ext}\OpenWithProgids"; ValueType: string; ValueName: "{#ProgId}"; ValueData: ""; Flags: uninsdeletevalue uninsdeletekeyifempty
Root: HKCU; Subkey: "Software\Classes\Applications\Guidance.exe\SupportedTypes"; ValueType: string; ValueName: "{#Ext}"; ValueData: ""
Root: HKCU; Subkey: "Software\Guidance\Capabilities\FileAssociations"; ValueType: string; ValueName: "{#Ext}"; ValueData: "{#ProgId}"
#endsub
#for {Index = 0; Index < DimOf(Extensions); Index++} RegisterExtension

[CustomMessages]
english.AppDescription=Open and edit Markdown documents, plain text and log files.
chinesesimplified.AppDescription=打开和编辑 Markdown 文档、纯文本及日志文件。
english.TextDocument=Guidance text document
chinesesimplified.TextDocument=Guidance 文本文档

[Run]
Filename: "{app}\Guidance.exe"; Description: "{cm:LaunchProgram,Guidance}"; Flags: nowait postinstall skipifsilent unchecked
