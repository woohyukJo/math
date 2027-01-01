# 전 진법 Lean 인계

[257진법 이상 인계](Large.ko.md)에서 전체 조건부 정리와 남은 가정, 검사 명령을 확인한다. 아래 표는 11~256진법의 비영 순환에 대한 검증 범위를 정리한다. [전체 안내](../HANDOFF.md)와 [손증명](../../notes/rivers/FiniteEntrance.md)을 함께 본다. 한 **행**은 진법과 음의 안정 순환 대표값의 쌍이다. **그룹**은 그 순환의 위상들을 주기 중 진법의 거듭제곱을 나누는 최대 약수로 분류한 것이다. 아래 세 작업은 같은 1,142행에 대한 서로 다른 조건을 다룬다.

| 주제 | 실제로 얻은 결론 | 다음에 연결할 곳 |
|---|---|---|
| [높이 상계](Peaks.ko.md) | 60개 묶음에서 1,142행, 3,896그룹을 모두 처리했다. [`Peak.all_peaks`](../Classification/Native/PeakData.lean)는 각 그룹의 하한 계수보다 1 낮은 곳에서 임의 시작 높이에 대한 선형 상계를 준다. | [`GroupTiming.Bounds.peak`](../Classification/General/GroupTiming.lean)에는 `Peak.covered_key`를 쓰면 된다. |
| [속도 하한](Speed.ko.md) | [`Block.all_speeds`](../Classification/Native/BlockData.lean)가 1,142행, 3,896그룹의 기울기 $b$ 하한을 준다. 일의 자리 검사 1,097행과 공간 블록 검사 45행을 합쳤다. | `GroupTiming.Bounds.slope_b`에는 `Block.speed_by_key`를 쓴다. |
| [지연 출발과 진입](Launch.ko.md) | [`Physical.exits_finalBlock`](../Classification/General/FinalBlock.lean)을 포함하여 `reach`, `left`, `finalBlock` 세 필드를 비교 가정에서 증명했다. | [`Physical.HoldTest`](../Classification/General/HoldTest.lean)와 행별 비교 가정을 공급한다. |

[2~256진법의 합류 판정](../Classification/Native/Through256.lean)은 모든 허용 시작값과 이동량에 대해 완결됐다. [영문 안내](../../notes/rivers/LeanThrough256.md)에는 명제와 검사 범위를 정리했다.

## 재개 순서

- [공통 조기 도달과 정지 이전 판정](Pre.ko.md)을 먼저 읽는다. [CommonExit](../Classification/Native/CommonExit.lean)의 `early_on_all_rows`는 모든 행에서 성립한다. 128~256진법은 `all_launches`가 폭을 포함한 출발 조건을 공급한다.
- [안쪽 부호 비교](../Classification/General/PreExtractLaw.lean)의 `Extract.intervals`가 `from_intervals`의 마지막 가정을 공급한다. [257진법 이상의 남은 입력](Large.ko.md)은 별도 인계에 정리했다. [일반 논증](../../notes/rivers/From128.md)과 [움직이는 격자](../../notes/rivers/MovingRows.md)를 참고한다.
- 높이 쪽은 재생성할 필요가 없다. 같은 소스와 캐시가 있으면 아래 `-Resume`으로 묶음별 검증값을 확인하고 집계만 다시 할 수 있다. 입력이나 검사기가 바뀌면 필요한 부분을 다시 계산한다.

## 검사와 신뢰 범위

작업 폴더는 `generalization/all_bases/lean`이다. 아래는 기존 집계와 캐시가 있는 환경의 개별 명령이다. 새 환경에서는 `./check-prehold.ps1 -Jobs 2 -Refresh`로 앞 단계부터 빌드한다. 전체 프로젝트를 다시 빌드할 필요가 없다.

```powershell
./check-general.ps1 -Threads 2
./check-ordered.ps1 -Threads 2
./check-peaks.ps1 -Status
./check-peaks.ps1 -Resume -Jobs 4 -ReserveGiB 8
./check-blocks.ps1 -Jobs 3
./check-units.ps1 -Jobs 3
./check-seeds.ps1 -Jobs 3
./check-exits.ps1 -Jobs 3
./check-words.ps1 -Jobs 3
./check-centers.ps1 -Jobs 2
./check-through127.ps1 -Jobs 2
./check-witness.ps1 -Jobs 2
./check-early.ps1 -Jobs 2
./check-preinv.ps1
./check-prehold.ps1 -Jobs 2
```

- 일반 증명의 공리 검사 범위는 [GeneralCheck.lean](../GeneralCheck.lean)의 목록으로 관리한다. 사용 가능한 공리는 `propext`, `Classical.choice`, `Quot.sound`이다. 기존의 1,500건 보고와 별개다.
- 속도 하한의 59행은 커널 계산, 나머지 1,083행은 `native_decide`를 쓴다. 높이 상계의 전체 집계, 네 자리 창, 7차 초기 손실, 마지막 셀, 부호 비교표, 올림 회복, 역상 계산, 두 자리 비교와 실패 라벨의 역방향 검사도 `native_decide`에 의존한다. 이 경로에서는 `Lean.ofReduceBool`을 추가로 신뢰한다. [요청 대응표](../Classification/General/ExitPartition.lean)를 포함한 순수 커널 검사는 `Classification.General` 아래에 분리했다.
- 수치 범위는 각 보조정리의 적용 범위다. 전체 추측의 Lean 완성률로 환산할 수 없다.
