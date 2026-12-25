# Run against the same GuidanceProbes binary and Qt DLLs as CTest.
# Example: .\tests\long_document.ps1 .\build\tests\GuidanceProbes.exe -Repeat 3
[CmdletBinding()]
param(
  [Parameter(Mandatory)][string]$Probe,
  [ValidateRange(10,1000)][int[]]$Sizes = @(10,100,500,1000),
  [ValidateRange(1,100)][int]$Repeat = 1,
  [ValidateRange(1,3600)][int]$TimeoutSeconds = 240,
  [ValidateRange(1,65536)][int]$MaxMiB = 2048
)
$ErrorActionPreference = 'Stop'
$binary = (Resolve-Path -LiteralPath $Probe).Path
foreach ($size in $Sizes) {
  $samples = [ordered]@{}
  $paint = @{}
  $work = @{}
  $peak = 0L
  for ($run = 1; $run -le $Repeat; ++$run) {
    $info = New-Object System.Diagnostics.ProcessStartInfo
    $info.FileName = $binary
    $info.WorkingDirectory = (Split-Path -Parent $PSScriptRoot)
    $info.UseShellExecute = $false
    $info.CreateNoWindow = $true
    $info.RedirectStandardError = $true
    $info.EnvironmentVariables['GUIDANCE_PROBE'] = 'long-document-probe'
    $info.EnvironmentVariables['GUIDANCE_LONG_K'] = [string]$size
    $info.EnvironmentVariables['QT_QPA_PLATFORM'] = 'offscreen'
    $info.EnvironmentVariables['QT_FORCE_STDERR_LOGGING'] = '1'
    $process = [System.Diagnostics.Process]::Start($info)
    try {
      $log = $process.StandardError.ReadToEndAsync()
      $timer = [Diagnostics.Stopwatch]::StartNew()
      while (!$process.WaitForExit(50)) {
        $process.Refresh()
        if ($process.HasExited) { break }
        $peak = [Math]::Max($peak, $process.PeakWorkingSet64)
        if ($timer.Elapsed.TotalSeconds -gt $TimeoutSeconds -or $peak -gt $MaxMiB * 1MB) {
          throw "Reached the time or working set limit at $size k, run $run"
        }
      }
      $trace = $log.GetAwaiter().GetResult()
      if ($process.ExitCode -ne 0) { throw "Probe failed ($($process.ExitCode)) $trace" }
      $seen = @{}
      foreach ($line in $trace -split '\r?\n') {
        if ($line -notmatch '^FRAME (\S+) .* frame=([0-9.]+) ') { continue }
        $event = $Matches[1]
        $seen[$event] += 1
        $key = "$event-$($seen[$event])"
        if (!$samples.Contains($key)) { $samples[$key] = @() }
        $samples[$key] += [double]::Parse($Matches[2], [Globalization.CultureInfo]::InvariantCulture)
        if ($line -match 'firstPaint=([0-9.]+) leaves=(\d+) partitions=(\d+)') {
          if (!$paint.ContainsKey($key)) { $paint[$key] = @(); $work[$key] = @(0,0) }
          $paint[$key] += [double]::Parse($Matches[1], [Globalization.CultureInfo]::InvariantCulture)
          $work[$key][0] = [Math]::Max([int]$work[$key][0], [int]$Matches[2])
          $work[$key][1] = [Math]::Max([int]$work[$key][1], [int]$Matches[3])
        }
        Write-Verbose "$size k run $run $line"
      }
      if (!$seen.ContainsKey('task-save')) { throw "Incomplete frame trace $trace" }
    } finally {
      if (!$process.HasExited) { $process.Kill(); $process.WaitForExit() }
      $process.Dispose()
    }
  }
  foreach ($key in $samples.Keys) {
    $times = @($samples[$key] | Sort-Object)
    $first = @($paint[$key] | Sort-Object)
    if ($first.Count -ne $Repeat) { throw "Incomplete $key first paint sample" }
    if ($times.Count -ne $Repeat) { throw "Incomplete $key sample" }
    $low = [int][Math]::Floor(($Repeat-1)/2)
    $high = [int][Math]::Floor($Repeat/2)
    [pscustomobject]@{
      SizeK = $size
      Frame = $key
      Runs = $Repeat
      MedianMs = ($times[$low] + $times[$high])/2
      P95Ms = $times[[int][Math]::Ceiling(.95*$Repeat)-1]
      MaxMs = $times[-1]
      FirstPaintMedianMs = ($first[$low] + $first[$high])/2
      FirstPaintP95Ms = $first[[int][Math]::Ceiling(.95*$Repeat)-1]
      FirstPaintMaxMs = $first[-1]
      MaxLeaves = $work[$key][0]
      MaxPartitions = $work[$key][1]
      RunPeakMiB = [Math]::Ceiling($peak/1MB)
    }
  }
}
