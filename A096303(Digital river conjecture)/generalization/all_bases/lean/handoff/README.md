# 전 진법 Lean 인계

11~256진법의 비영 순환에 대한 검증 범위를 정리한다. [전체 안내](../HANDOFF.md)와 [손증명](../../notes/rivers/FiniteEntrance.md)을 함께 본다. 한 **행**은 진법과 음의 안정 순환 대표값의 쌍이다. **그룹**은 그 순환의 위상들을 주기 중 진법의 거듭제곱을 나누는 최대 약수로 분류한 것이다. 세 작업은 같은 1,142행에 대한 서로 다른 조건을 다룬다.

| 주제 | 실제로 얻은 결론 | 다음에 연결할 곳 |
|---|---|---|
| [높이 상계](Peaks.ko.md) | 60개 묶음에서 1,142행, 3,896그룹을 모두 처리했다. [`Peak.all_peaks`](../Classification/Native/PeakData.lean)는 각 그룹의 하한 계수보다 1 낮은 곳에서 임의 시작 높이에 대한 선형 상계를 준다. | [`GroupTiming.Bounds.peak`](../Classification/General/GroupTiming.lean)에는 `Peak.covered_key`를 쓰면 된다. |
| [속도 하한](Speed.ko.md) | [`Block.all_speeds`](../Classification/Native/BlockData.lean)가 1,142행, 3,896그룹의 기울기 $b$ 하한을 준다. 일의 자리 검사 1,097행과 공간 블록 검사 45행을 합쳤다. | `GroupTiming.Bounds.slope_b`에는 `Block.speed_by_key`를 쓴다. |
| [지연 출발과 진입](Launch.ko.md) | [`Physical.exits_finalBlock`](../Classification/General/FinalBlock.lean)을 포함하여 `reach`, `left`, `finalBlock` 세 필드를 비교 가정에서 증명했다. | [`Physical.HoldTest`](../Classification/General/HoldTest.lean)와 행별 비교 가정을 공급한다. |

[11~127의 정지 이후 판정](Post.ko.md)은 아래 공통 조건을 개별 진법의 비교 점화식 조건으로 줄였다. [`Native.Post.through127`](../Classification/Native/BlockPost.lean)은 이 범위의 높이와 속도 가정을 모두 제거했다. [폭 1 끝점 판정](../../notes/rivers/TerminalGap.md)을 별도 가정에서 제거했다. [폭 3의 끝점](../Classification/General/WideExit.lean)도 29건의 직선 배제 조건으로 줄였다. `Native.Post.via_units`에는 조기 도달과 이 배제만 남는다. 11~42진법에는 조기 도달만 필요하다. [한 위상 손실](../../notes/rivers/UnitWitness.md)을 쓰는 `via_losses`도 있다. 일정 차수 이후의 무한 조건은 [7차 초기 손실](../Classification/General/SeedCriterion.lean)로 줄였다. `./check-units.ps1 -Jobs 3`에서 `Native.Post.via_seeds`를 확인한다.

## 최종 정리까지의 의존 관계

[진입 정리](../Classification/General/EntranceCriterion.lean)의 `Physical.Inputs.meet_iff`는 `Inputs b m e`를 **가정**한다. [조건을 줄인 판정](../Classification/General/HoldTest.lean)의 `Physical.ReducedInputs.meet_iff`에 다음 자료를 전달한다.

1. `Requests.estimates`에서 해당 행의 자료를 고른다. `Requests.row_covered`와 `Requests.estimate_covered`로 진법과 대표값을 맞춘다. 표의 위상 집합과 시간 부등식은 [커널 검사](../GeneralCheck.lean)에 포함되어 있다.
2. `Physical.Prices F`의 부모 구조 `GroupTiming.Bounds`를 채운다. `peak`는 위의 전체 검사, `slope_b`는 위의 전체 속도 하한을 쓴다. `range`와 `slope_one`은 선택한 단위 기울기 계수에 대한 별개 조건이다.
3. `Prices` 자체의 `speed_ok`, `survive`, `adjacent`를 증명한다. 실제 실패에 붙인 속도와 표가 허용하는 값, 연속한 두 실패의 부등식을 잇는 단계다. 표에서 가능한 연속열이 없다는 유한 검사와 구분한다.
4. `Launches F`의 공통 조기 도달과 진입 폭, 조건부 낮은 계수의 조기 도달을 공급한다. `PlacementTests F e m`은 등차수열 또는 예외 집합을 피한 공통 높이에서, 시간 창 안의 마지막 정지가 다음 진입을 놓치면 지정된 실패 라벨을 갖는다는 `HoldTest`를 요구한다. 지연 출발과 마지막 블록 자체는 조립됐다.
5. `Physical.Inputs.rows` 이후의 합류 환원은 이미 있다. 이 경로를 완성해도 257진법 이상 비영 순환의 일반 손증명은 별도의 형식화 대상이다.

## 재개 순서

- 진입 쪽은 [남은 정지 판정](../Classification/General/HoldTest.lean)과 [너비의 조건](../Classification/General/LastWidths.lean)을 본다. 두 경로의 출발 조건과 다음 증명은 [마지막 두 블록](Launch.ko.md)에 있다.
- 11~127에서는 [조기 도달과 폭 3의 기울기 1 직선 배제](Post.ko.md)만 남는다. 속도 하한은 11~256 모두 재사용할 수 있다.
- 높이 쪽은 재생성할 필요가 없다. 같은 소스와 캐시가 있으면 아래 `-Resume`으로 묶음별 검증값을 확인하고 집계만 다시 할 수 있다. 입력이나 검사기가 바뀌면 필요한 부분을 다시 계산한다.

## 검사와 신뢰 범위

작업 폴더는 `generalization/all_bases/lean`이다. 아래 각 명령은 독립적으로 쓴다. 전체 프로젝트를 다시 빌드할 필요가 없다.

```powershell
./check-general.ps1 -Threads 2
./check-ordered.ps1 -Threads 2
./check-peaks.ps1 -Status
./check-peaks.ps1 -Resume -Jobs 4 -ReserveGiB 8
./check-blocks.ps1 -Jobs 3
```

- 일반 증명 653개 선언의 공리 검사가 통과했다. 사용 가능한 공리는 `propext`, `Classical.choice`, `Quot.sound`이다. 기존의 1,500건 보고와 별개다.
- 속도 하한의 59행은 커널 계산, 나머지 1,083행은 `native_decide`를 쓴다. 높이 상계의 전체 집계도 `native_decide`에 의존한다. 이 경로에서는 `Lean.ofReduceBool`을 추가로 신뢰한다. 순수 커널 검사는 `Classification.General` 아래에 분리했다.
- 수치 범위는 각 보조정리의 적용 범위다. 전체 추측의 Lean 완성률로 환산할 수 없다.
