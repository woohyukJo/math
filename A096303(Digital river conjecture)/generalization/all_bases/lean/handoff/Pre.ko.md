# 128~256진법의 공통 조기 도달과 정지 이전 판정

[CommonExit.lean](../Classification/Native/CommonExit.lean)의 `Classification.Native.early_on_all_rows`는 11~256진법의 모든 비영 순환에서 `Launch.Early`를 증명한다. 128~256에서 `all_launches`는 단위 기울기 계수와 실패 라벨을 어떻게 정하든 필요한 출발 조건을 모두 준다. 이 구간의 합류 판정은 아래 두 조건을 가정한다. 2~127의 [전체 판정](Early.ko.md)은 이 조건과 독립이다.

## 공통 조기 도달의 증명

[두 자리 비교](../../notes/comparison/DigitWitness.md)의 계수 $A=C$에서 $B=b^2$로 쓴다. 각 위상에 대해 시계가 $B$의 배수일 때의 보조 높이만 고정한다. [입력](../Classification/General/WideWitnessInputs.lean)을 만드는 C 계산은 후보를 제안한다. [Lean 검사기](../Classification/General/WideWitnessEval.lean)는 계수 $A-1$에서 한 칸씩 부호 있는 비교를 수행해 허용 띠, 다음 위상 원점으로의 연결, 마지막 $6B$의 부족량 검사를 확인한다. [대응 정리](../Classification/General/WideWitnessCover.lean)가 각 행과 각 위상의 증인을 준다.

[한 단위 올리기](../Classification/General/WideLoss.lean)에서 실제 높이를 $x$, 보조 높이를 $U$라 두면 $x+1-U$는 $b-1$의 배수다. $U\le x+B$가 깨지는 첫 걸음에서는 입력에서 $x+1-U\ge b-1$, 출력에서 $U'-x'\ge B+b-1$이다. 이 두 간격 때문에 [자리올림 차수](../Classification/General/WidePivot.lean)가 적어도 $b+4$다. [역방향 상계](../Classification/General/WideReverse.lean)와 [회복](../Classification/General/WideRecover.lean)을 거쳐 [마지막 여섯 칸](../Classification/General/WideFinish.lean)에서 실제 경로의 미도달을 배제한다. 이 부분은 $b\ge128$에 대한 커널 증명이고, 각 증인을 공급하는 유한 검사는 `Lean.ofReduceBool`에 의존한다.

## 정지 시각과 두 갈래의 진입

[영문 안내](../../notes/rivers/LeanPreHold.md)에 원고와 Lean 표가 달라지는 이유를 기록했다. [기울기 1의 계수](../Classification/General/PreThreshold.lean)는 실현하는 계수의 최솟값과 $C$ 중 작은 쪽으로 정한다. $C$보다 작을 때만 실제 직선이 있어야 한다. [빠른 통과](../Classification/General/PreHigh.lean)는 순환의 낮은 대표값 중 가장 큰 수를 $L$이라 할 때 $L+3$ 이상에서 항상 성공한다. 따라서 실패 그룹에서는 실제로 실현되는 첫 속도선의 가격 $g$를 쓸 수 있다.

$P=b^h$, $Q=P/b$, $R=Q/b$로 둔다. $j$번 블록의 마지막 정지 시각 $T=qQ+u$에 대해 $A=C+j-q$이다. [두 관측](../Classification/General/PreCuts.lean)은 통과 그룹에서 $(A-d+1)R<u<Q-R$을 준다. 여기서 $d$는 순환 전체의 공통 하한이다. [빠른 비교의 지연 상계](../Classification/General/PreDelay.lean)에 필요한 11,752개의 엄격한 부등식은 커널이 계산한다. [종점 양자택일](../Classification/General/PreTerminal.lean)은 실제 첫 속도선의 존재를 가정하지 않는다.

- 정지 이후 그룹에서 $A$가 단위 계수 이하이면 [좁은 진입](../Classification/General/PreSmallTail.lean)이 적용된다. 이를 3번 이후 모든 시간 검사에 반영해 단위 계수의 상한을 $C$로 통일했다.
- $A$가 더 크면 [이른 정지 뒤의 왼쪽 진입](../Classification/General/PreArrival.lean)의 `Release`가 필요하다. 궤도 두 개에 대한 위치 선택은 [배치 전달](../Classification/General/PreTransfer.lean)의 `Places`가 담당한다.

## 재개할 명제

[통합 정리](../Classification/Native/PreHold.lean)의 `from_windows_and_release`에 [`Physical.Pre.OpenBase`](../Classification/General/PreRoute.lean)를 공급한다. 각 행에서 다음 두 명제가 남았다.

1. [`Windows.last`](../Classification/General/PreWindow.lean)는 빠른 통과 실패 시 $g$ 또는 $g+1$ 중 하나에서 필요한 모든 직전 위상이 임의로 높은 차수의 정시 도달을 갖는다는 명제다. [실제 도달에서 역방향 점화식으로의 환원](../Classification/General/PreZeroLaunch.lean), [유한 역상 판정](../Classification/General/PreInvCover.lean)과 [실패 라벨](../Classification/General/PreMark.lean)은 이미 있다. 한 순환 안에서 같은 하한을 쓰므로 이웃한 두 그룹의 실제 $g$를 비교할 필요가 없다.
2. [`Places r D e m (FreeHeight r D)`](../Classification/General/PreLocation.lean)는 이른 정지 뒤의 왼쪽 진입을 보장하는 높이 선택이다. [가변 높이](../../notes/rivers/VariableHeights.md)와 [마지막 초기화](../../notes/comparison/LastReset.md)를 참조한다.

## 검사

`generalization/all_bases/lean`에서 `./check-prehold.ps1 -Refresh -Jobs 2`를 실행하면 공통 조기 도달, 역상 검사와 조건부 정리를 함께 확인한다. 기존 집계가 있으면 `-Refresh`를 생략할 수 있다. `./check-witness.ps1 -CheckInputs -Jobs 2`는 [입력 생성기](../../notes/comparison/emit_witness.py)로 원점 목록도 대조한다. [지연 부등식 생성기](../../notes/comparison/emit_predelay.py)는 `python -B ../notes/comparison/emit_predelay.py --check`로 확인한다.
