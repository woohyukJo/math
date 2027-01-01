# 128~256진법의 공통 조기 도달과 정지 이전 판정

[CommonExit.lean](../Classification/Native/CommonExit.lean)의 `Classification.Native.early_on_all_rows`는 11~256진법의 모든 비영 순환에서 `Launch.Early`를 증명한다. 128~256에서 `all_launches`는 단위 기울기 계수와 실패 라벨을 어떻게 정하든 필요한 출발 조건을 모두 준다. 이 구간의 합류 정리 `from_pre_hold`에는 아직 [`Physical.Pre.Inputs`](../Classification/General/PreReduce.lean)가 필요하다. 2~127의 [전체 판정](Early.ko.md)은 이 조건과 독립이다.

## 공통 조기 도달의 증명

[두 자리 비교](../../notes/comparison/DigitWitness.md)의 계수 $A=C$에서 $B=b^2$로 쓴다. 각 위상에 대해 시계가 $B$의 배수일 때의 보조 높이만 고정한다. [입력](../Classification/General/WideWitnessInputs.lean)을 만드는 C 계산은 후보를 제안한다. [Lean 검사기](../Classification/General/WideWitnessEval.lean)는 계수 $A-1$에서 한 칸씩 부호 있는 비교를 수행해 허용 띠, 다음 위상 원점으로의 연결, 마지막 $6B$의 부족량 검사를 확인한다. [대응 정리](../Classification/General/WideWitnessCover.lean)가 각 행과 각 위상의 증인을 준다.

[한 단위 올리기](../Classification/General/WideLoss.lean)에서 실제 높이를 $x$, 보조 높이를 $U$라 두면 $x+1-U$는 $b-1$의 배수다. $U\le x+B$가 깨지는 첫 걸음에서는 입력에서 $x+1-U\ge b-1$, 출력에서 $U'-x'\ge B+b-1$이다. 이 두 간격 때문에 [자리올림 차수](../Classification/General/WidePivot.lean)가 적어도 $b+4$다. [역방향 상계](../Classification/General/WideReverse.lean)와 [회복](../Classification/General/WideRecover.lean)을 거쳐 [마지막 여섯 칸](../Classification/General/WideFinish.lean)에서 실제 경로의 미도달을 배제한다. 이 부분은 $b\ge128$에 대한 커널 증명이고, 각 증인을 공급하는 유한 검사는 `Lean.ofReduceBool`에 의존한다.

## 재개할 명제

[정지 직전 그룹의 비교](../../notes/rivers/EntranceChain.md#5-using-a-fast-passage-on-the-group-before-the-hold)를 [`Remaining`](../Classification/General/PreReduce.lean)으로 옮긴다. 해당 행마다 같은 `unit`과 `tag`로 다음 조건을 함께 충족해야 한다.

1. [`UnitPrices`](../Classification/General/PrePrices.lean)는 그룹별 `unit i`가 `localFloor D i` 이상, `SiteTiming.cap D i` 이하이고 실현되는 모든 기울기 1 직선의 계수 이하임을 요구한다.
2. [`Failures`](../Classification/General/PrePrices.lean)에서 `tag i = some k`이면 $k$는 기울기 $b$ 직선의 계수 하한이자 허용 라벨이다. 다음 그룹에도 라벨 $l$이 있다면 $k\le l+1$이다. 2번 블록의 라벨은 항상 $b$이다.
3. [`PlacementTests`](../Classification/General/HoldTest.lean)는 두 실제 궤도에 함께 쓸 높이에서 마지막 정지 판정을 요구한다. 3번 이상 블록에서 시각 조건을 만족하는 마지막 정지가 다음 진입을 놓친다면, 정지 직전 그룹에 라벨이 있어야 한다. 동치로 라벨을 생략한 그룹에서는 진입을 보인다. [가변 높이](../../notes/rivers/VariableHeights.md)와 [좁은 진입](../../notes/rivers/FullBand.md)을 참고한다.

## 검사

`generalization/all_bases/lean`에서 `./check-early.ps1 -Refresh -Jobs 2`를 실행하면 127까지의 합류 판정과 두 자리 비교를 집계하고 최종 정리별 공리를 확인한다. 기존 집계가 있으면 `-Refresh`를 생략할 수 있다. `./check-witness.ps1 -CheckInputs -Jobs 2`는 [입력 생성기](../../notes/comparison/emit_witness.py)로 원점 목록도 대조한다.
