# 11~256진법의 그룹별 상한 검사

작업 위치는 `generalization/all_bases/lean`이다. 아래 명령은 이 폴더에서 Windows PowerShell과 프로젝트의 Lean 4.19.0으로 실행한다.

## 어느 명제까지 증명하는가

목표는 `GroupTiming.Bounds`의 `peak` 필드다. `Requests.records`의 각 행 `(r,d)`에서 모든 그룹에 대해 다음을 얻는다.

```lean
∀ i < r.groups, ∃ K,
  Matched.PeakAt r.b (GroupTiming.localFloor d i - 1) K (Matched.Group r i)
```

`PeakAt`은 해당 위상의 모든 허용 경로에서 마지막 높이가 시작 높이에 1을 더한 값의 `K`배 이하라는 뜻이다. 증명에 쓰는 `K`는 `2*r.b^21`이다. 속도 조건과 다른 필드, 전체 합류 명제는 여기서 다루지 않는다.

## 파일과 정리

아래 일반 증명의 경로는 `Classification/General/`이고 네임스페이스는 `Classification.General`이다.

- `PeakUpper.lean`, `PeakBlocks.lean`, `PeakWord.lean`, `PeakSeed.lean`에서 상한을 주는 네 자리 구간과 위상 이동을 정의한다. `PeakWord.Rotations.small_peak`가 작은 시작값의 상한을 준다.
- `PeakLiftBlocks.lean`, `PeakLift.lean`, `PeakRotations.lean`에서 더 큰 높이와 더 작은 계수로 넓힌다. `PeakWord.Rotations.linear`가 위의 선형 상한을 준다.
- `ProgressionMax.lean`, `PeakMachine.lean`, `PeakCheck.lean`은 같은 나머지를 갖는 값들의 최댓값과 유한 계산기를 연결한다. `PeakWord.check_sound`와 `PeakWord.shortTest_sound`가 직접 검사와 두 자리 검사 각각의 타당성을 증명한다.
- `PeakSkip.lean`, `PeakSkipChain.lean`, `PeakSkipRun.lean`, `PeakSkipRotations.lean`은 두 자리 검사를 통과한 구간을 건너뛰는 계산을 정당화한다. 핵심 정리는 `PeakWord.SkipChecks.sound`, `PeakWord.skipRotations_sound`, `PeakWord.peak_of_skipRotationCheck`다.
- `PeakEleven.lean`, `PeakElevenRow.lean`은 11진법의 독립적인 커널 증명이다. `PeakWord.eleven_results`는 계수 0, 입력 2·4·8·16의 결과 56·60·58·54를 `decide +kernel`로 증명한다. `PeakWord.eleven_peak_field`는 이를 실제 행에 적용한다. 이번 전체 검사에서는 이미 빌드된 결과의 공리 목록만 확인했다.
- `PeakPayload.lean`은 유한 검사 `PeakBatch.Part.test`와 실패 위치 확인용 `Part.failures`를 둔다. `PeakInputs.lean`은 생성된 입력이다. `PeakBatch.lean`의 `reference_eq`와 `rotations_eq`는 계산식이 앞서 증명한 검사와 정의상 같음을 보인다.
- `PeakBatch.roster`는 입력을 원본 `ObstructionData.lean`과 `RequestsInputs.lean`에서 얻은 `Requests.records`와 대조한다. `PeakBatch.all_peaks_of_checked`는 행의 소속을, `PeakBatch.peaks_by_key`는 진법과 대표값의 일치를 사용한다. 두 정리 모두 `PeakBatch.parts.all PeakBatch.Part.test = true`를 가정한다.
- `Classification/Native/PeakPart000.lean`부터 `PeakPart059.lean`까지 각각 구체적인 불리언 검사 한 건만 `native_decide`로 증명한다. `Classification/Native/PeakData.lean`의 `Classification.Native.Peak.checked`가 그 결과를 합친다. 기록 소속을 알고 있으면 `Classification.Native.Peak.all_peaks`, 두 키를 알고 있으면 `Classification.Native.Peak.covered_key`를 사용한다.

## 수량과 신뢰 범위

`PeakBatch.roster_counts`는 1,142개 행, 3,896개 원래 그룹, 네 자리 기준 3,864개 검사 항목, 21,568개 위상, 묶음 경계의 중복을 포함한 938개 기준 검사 쌍을 공리 없이 확인한다. 194진법 대표값 1과 5의 두 행은 각 32개 그룹이 16개 검사 항목을 공유한다. 검사 계수가 실제 요구 계수보다 높은 경우에는 더 낮은 계수에 대한 비교 정리를 쓴다.

`PeakBatch.roster`의 공리 목록은 `propext` 하나다. `all_peaks_of_checked`, `peaks_by_key`, `eleven_peak_field`의 목록은 `propext`, `Classical.choice`, `Quot.sound`이고 `eleven_results`에는 공리가 없다. 일반 모듈에는 네이티브 계산을 신뢰해야 하는 증명이 없다. 전체 수치 검증의 네이티브 모듈은 Lean 컴파일러가 계산한 불리언 결과를 신뢰하는 `Lean.ofReduceBool`을 추가로 사용한다. 순수 커널만 허용하는 검사에서는 `Classification.Native`를 가져오지 않는다.

## 재현과 재개

```powershell
# 입력 소스와 원본 계산기의 기준 계수 251개를 대조한다.
uv run --offline python -B ../notes/rivers/emit_peaks.py --check --verify-references

# 일반 증명과 입력 대응만 검사한다.
$env:LEAN_NUM_THREADS = '1'
lake build +Classification.General.PeakBatch

# 전체 검사를 시작한다. 각 작업은 한 스레드만 쓴다.
./check-peaks.ps1 -Jobs 4 -ReserveGiB 8

# 진행 중에는 다른 터미널에서 현황을 읽는다.
./check-peaks.ps1 -Status

# 중단된 작업을 다시 시작하거나 이미 통과한 묶음을 이용해 최종 집계를 검사한다.
./check-peaks.ps1 -Resume -Jobs 4 -ReserveGiB 8

# 특정 묶음만 확인하는 예다. 이 모드에서는 최종 집계를 만들지 않는다.
./check-peaks.ps1 -Resume -Parts '16,50,53'
```

- `../notes/rivers/emit_peaks.py`를 옵션 없이 실행하면 입력과 네이티브 소스를 다시 생성한다. `--check`는 파일을 바꾸지 않는다. 선택 옵션 `--verify-references`는 `floor_cells.h`의 `small`에 전체 나머지 목록을 주어 기준 계수를 다시 찾는다. C 컴파일러가 필요하다. 이 대조에서 251개가 모두 일치했다. Lean 증명은 C 프로그램의 정확성을 가정하지 않는다.
- `check-peaks.ps1`은 `PeakPayload:dynlib`와 `PeakBatch`만 대상으로 지정해 빌드하고 `../notes/rivers/run_peaks.py`로 산술 검사를 실행한다. Windows에서 DLL을 찾도록 작업 프로세스의 `PATH`와 `LEAN_PATH`를 지정한다. DLL 없이 일반 빌드로 네이티브 묶음을 다시 계산하면 더 오래 걸릴 수 있다.
- 진행 기록은 `.lake/build/peak-check/progress.log`, 작업별 결과와 진단은 같은 폴더의 `PeakPartNNN.json`, `PeakPartNNN.log`에 있다. 완료 모듈은 `.lake/build/lib/lean/Classification/Native/`에 있다. `-Resume`은 입력, 계산기, 작업 소스와 결과 파일의 검증값이 맞을 때만 재사용한다. 검사 중에는 같은 묶음을 다시 시작하지 않는다. 캐시를 지우면 계산을 재개할 수 없다.
- 사용 가능한 물리 메모리가 예약량에 0.5 GiB를 더한 값보다 적으면 새 작업을 시작하지 않는다. 작업 기록이 멈추면 먼저 `-Status`로 메모리를 확인한다. 입력을 바꾼 경우 생성기를 다시 실행하고 일반 모듈의 `roster` 검사도 확인한다.

## 이번 실행 결과

2026년 12월 30일에 작업 4개를 병렬로 실행해 **60개 묶음을 모두 통과**했다. 산술 검사 시간은 34분 44.46초, 작업별 소요 시간의 합은 8,223.4초였다. 실패한 묶음은 없고 개별 진단 로그 60개는 모두 비었다.

`./check-peaks.ps1 -Jobs 4 -ReserveGiB 8 -Resume`으로 결과 60개를 전부 재사용해 `PeakData.olean`을 만들었다. 일곱 정리의 공리 검사까지 통과했고 종료 코드는 0이었다. 네이티브 정리 `checked`의 공리는 `propext`와 `Lean.ofReduceBool`이다. `all_peaks`와 `covered_key`의 공리는 `propext`, `Classical.choice`, `Lean.ofReduceBool`, `Quot.sound`이다.

요청된 상한 검사와 집계에는 미완료 항목이 없다. 11진법의 독립 증명과 달리 전체 60개 묶음의 산술 계산을 커널만으로 다시 증명하지는 않았다. 커널만 쓰는 후속 작업에서는 `all_peaks_of_checked`의 검사 가정을 별도로 증명해야 한다.
