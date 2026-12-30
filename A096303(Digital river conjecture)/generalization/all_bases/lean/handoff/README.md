# 전 진법 Lean 인계 · 2026-12-30

11~256진법의 비영 순환에 관한 세 작업은 아래 지점에서 멈췄다. [전체 안내](../HANDOFF.md)와 [손증명](../../notes/rivers/FiniteEntrance.md)을 함께 본다. 한 **행**은 진법과 음의 안정 순환 대표값의 쌍이다. **그룹**은 그 순환의 위상들을 주기 중 진법의 거듭제곱을 나누는 최대 약수로 분류한 것이다. 세 작업은 같은 1,142행에 대한 서로 다른 조건을 다룬다.

| 주제 | 실제로 얻은 결론 | 다음에 연결할 곳 |
|---|---|---|
| [높이 상계](Peaks.ko.md) | 60개 묶음에서 1,142행, 3,896그룹을 모두 처리했다. [`Peak.all_peaks`](../Classification/Native/PeakData.lean)는 각 그룹의 하한 계수보다 1 낮은 곳에서 임의 시작 높이에 대한 선형 상계를 준다. | [`GroupTiming.Bounds.peak`](../Classification/General/GroupTiming.lean)에는 `Peak.covered_key`를 쓰면 된다. |
| [속도 하한](Speed.ko.md) | [`OrderedCharge.covered`](../Classification/Native/OrderedData.lean)가 1,097행, 3,774그룹의 기울기 $b$ 하한을 준다. 67진법부터 256진법까지는 전 행이 여기에 속한다. | [잔여 목록](../Classification/General/OrderedRoster.lean)의 45행, 122그룹에서 `Speeds`를 얻어 `OrderedCharge.reduction`에 전달한다. |
| [지연 출발과 진입](Launch.ko.md) | [`Physical.exits_left`](../Classification/General/LeftLaunch.lean)와 [`Physical.eventual_reach`](../Classification/General/DelayReach.lean)를 증명했다. 후자는 공통 조기 도달과 왼쪽 폭 하한을 받는다. | [`Physical.Exits`](../Classification/General/PhysicalEntrance.lean)의 `finalBlock`과 `filter`가 남았다. 앞 두 필드에 필요한 행별 가정도 주어야 한다. |

## 최종 정리까지의 의존 관계

[진입 정리](../Classification/General/EntranceCriterion.lean)의 `Physical.Inputs.meet_iff`는 `Inputs b m e`를 **가정**한다. 11~256진법에서 이 가정을 없애려면 아래 항목을 같은 행 자료에 대해 완성해야 한다.

1. `Requests.estimates`에서 해당 행의 자료를 고른다. `Requests.row_covered`와 `Requests.estimate_covered`로 진법과 대표값을 맞춘다. 표의 위상 집합과 시간 부등식은 [커널 검사](../GeneralCheck.lean)에 포함되어 있다.
2. `Physical.Prices F`의 부모 구조 `GroupTiming.Bounds`를 채운다. `peak`는 위의 전체 검사, `slope_b`는 위의 속도 하한과 잔여 행 증명을 쓴다. `range`와 `slope_one`은 선택한 단위 기울기 계수에 대한 별개 조건이다.
3. `Prices` 자체의 `speed_ok`, `survive`, `adjacent`를 증명한다. 실제 실패에 붙인 속도와 표가 허용하는 값, 연속한 두 실패의 부등식을 잇는 단계다. 표에서 가능한 연속열이 없다는 유한 검사와 구분한다.
4. `Direct F e` 또는 `Shifted F e m`을 공급한다. 전자는 등차수열에서, 후자는 국소 통과와 예외 집합을 이용해 양쪽에 공통으로 쓸 높이에서 `Exits`를 요구한다. `reach`와 `left` 외에 마지막 정지의 분류인 `filter`, 1번 블록에서 0번 블록의 새 정지까지 가는 `finalBlock`이 필요하다.
5. `Physical.Inputs.rows` 이후의 합류 환원은 이미 있다. 이 경로를 완성해도 257진법 이상 비영 순환의 일반 손증명은 별도의 형식화 대상이다.

## 재개 순서

- 진입 쪽은 [`DelayPlan.forces_at_cut`](../Classification/General/DelayEndpoint.lean), [`FirstEntry.zero_fresh`](../Classification/General/FreeTail.lean)부터 확인한다. 1번 블록의 왼쪽과 오른쪽 진입을 정지 횟수로 나누어 `finalBlock`을 조립하는 것이 다음 작업이다.
- 잔여 속도 쪽은 [`Block.Graph.path`](../Classification/General/BlockPath.lean)에서 시작한다. 양 끝 오차를 처리하고 유한 그래프와 큰 점프의 두 가정을 검사해야 한다. C 탐색 결과만으로 이 가정들이 Lean에서 증명되지는 않는다.
- 높이 쪽은 재생성할 필요가 없다. 같은 소스와 캐시가 있으면 아래 `-Resume`으로 묶음별 검증값을 확인하고 집계만 다시 할 수 있다. 입력이나 검사기가 바뀌면 필요한 부분을 다시 계산한다.

## 검사와 신뢰 범위

작업 폴더는 `generalization/all_bases/lean`이다. 아래 각 명령은 독립적으로 쓴다. 전체 프로젝트를 다시 빌드할 필요가 없다.

```powershell
./check-general.ps1 -Threads 2
./check-ordered.ps1 -Threads 2
./check-peaks.ps1 -Status
./check-peaks.ps1 -Resume -Jobs 4 -ReserveGiB 8
```

- 일반 증명 453개 선언의 공리 검사가 통과했다. 사용 가능한 공리는 `propext`, `Classical.choice`, `Quot.sound`이다. 기존의 1,500건 보고와 별개다.
- 속도 하한의 59행은 커널 계산, 1,038행은 `native_decide`를 쓴다. 높이 상계의 전체 집계도 `native_decide`에 의존한다. 이 경로에서는 `Lean.ofReduceBool`을 추가로 신뢰한다. 순수 커널 검사는 `Classification.General` 아래에 분리했다.
- 수치 범위는 각 보조정리의 적용 범위다. 전체 추측의 Lean 완성률로 환산할 수 없다. 세 담당자 모두 다음 작업을 시작하지 않고 위 지점에서 멈췄다.
