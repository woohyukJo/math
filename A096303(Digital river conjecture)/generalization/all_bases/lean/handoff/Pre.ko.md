# 128~256진법의 공통 조기 도달과 정지 이전 판정

[CommonExit.lean](../Classification/Native/CommonExit.lean)의 `Classification.Native.early_on_all_rows`는 11~256진법의 모든 비영 순환에서 `Launch.Early`를 증명한다. 128~256에서 `all_launches`는 단위 기울기 계수와 실패 라벨을 어떻게 정하든 필요한 출발 조건을 모두 준다. [최종 판정](../Classification/Native/Through256.lean)은 비교 가정 없이 성립한다. 2~127의 [전체 판정](Early.ko.md)은 이 조건과 독립이다.

## 공통 조기 도달의 증명

[두 자리 비교](../../notes/comparison/DigitWitness.md)의 계수 $A=C$에서 $B=b^2$로 쓴다. 각 위상에 대해 시계가 $B$의 배수일 때의 보조 높이만 고정한다. [입력](../Classification/General/WideWitnessInputs.lean)을 만드는 C 계산은 후보를 제안한다. [Lean 검사기](../Classification/General/WideWitnessEval.lean)는 계수 $A-1$에서 한 칸씩 부호 있는 비교를 수행해 허용 띠, 다음 위상 원점으로의 연결, 마지막 $6B$의 부족량 검사를 확인한다. [대응 정리](../Classification/General/WideWitnessCover.lean)가 각 행과 각 위상의 증인을 준다.

[한 단위 올리기](../Classification/General/WideLoss.lean)에서 실제 높이를 $x$, 보조 높이를 $U$라 두면 $x+1-U$는 $b-1$의 배수다. $U\le x+B$가 깨지는 첫 걸음에서는 입력에서 $x+1-U\ge b-1$, 출력에서 $U'-x'\ge B+b-1$이다. 이 두 간격 때문에 [자리올림 차수](../Classification/General/WidePivot.lean)가 적어도 $b+4$다. [역방향 상계](../Classification/General/WideReverse.lean)와 [회복](../Classification/General/WideRecover.lean)을 거쳐 [마지막 여섯 칸](../Classification/General/WideFinish.lean)에서 실제 경로의 미도달을 배제한다. 이 부분은 $b\ge128$에 대한 커널 증명이고, 각 증인을 공급하는 유한 검사는 `Lean.ofReduceBool`에 의존한다.

## 정지 시각과 두 갈래의 진입

[영문 안내](../../notes/rivers/LeanPreHold.md)에 원고와 Lean 표가 달라지는 이유를 기록했다. [기울기 1의 계수](../Classification/General/PreThreshold.lean)는 실현하는 계수의 최솟값과 $C$ 중 작은 쪽으로 정한다. $C$보다 작을 때만 실제 직선이 있어야 한다. [빠른 통과](../Classification/General/PreHigh.lean)는 순환의 낮은 대표값 중 가장 큰 수를 $L$이라 할 때 $L+3$ 이상에서 항상 성공한다. 따라서 실패 그룹에서는 실제로 실현되는 첫 속도선의 가격 $g$를 쓸 수 있다.

$P=b^h$, $Q=P/b$, $R=Q/b$로 둔다. $j$번 블록의 마지막 정지 시각 $T=qQ+u$에 대해 $A=C+j-q$이다. [두 관측](../Classification/General/PreCuts.lean)은 통과 그룹에서 $(A-d+1)R<u<Q-R$을 준다. 여기서 $d$는 순환 전체의 공통 하한이다. [빠른 비교의 지연 상계](../Classification/General/PreDelay.lean)에 필요한 11,752개의 엄격한 부등식은 커널이 계산한다. [종점 양자택일](../Classification/General/PreTerminal.lean)은 실제 첫 속도선의 존재를 가정하지 않는다.

- 정지 이후 그룹에서 $A$가 단위 계수 이하이면 [좁은 진입](../Classification/General/PreSmallTail.lean)이 적용된다. 이를 3번 이후 모든 시간 검사에 반영해 단위 계수의 상한을 $C$로 통일했다.
- $A$가 더 크면 [이른 정지 뒤의 왼쪽 진입](../Classification/General/PreArrival.lean)의 `Release`가 필요하다. 궤도 두 개에 대한 위치 선택은 [배치 전달](../Classification/General/PreTransfer.lean)의 `Places`가 담당한다.

## 빠른 직선의 합류 증명

[통합 정리](../Classification/Native/PreHold.lean)의 `from_intervals`에서는 `PreFast.Prices.Intervals`가 각 행에서 성립하면 모든 이동량의 합류 판정을 얻는다. [부호 궤도에서 여섯 구간을 추출](../Classification/General/PreExtractLaw.lean)해 이 가정을 모두 공급했다.

**빠른 직선의 다음 계수**인 [`NextPrice`](../Classification/General/PreLocal.lean)를 증명했다. $g$에서 첫 통과에 실패하고 필요한 모든 위상의 정시 도달을 얻지 못한 경우를 본다. [첫 표의 안정화](../Classification/General/PreTag.lean)와 [모두 미달인 경우의 배제](../Classification/General/PreMiss.lean)로 태그마다 기록이 하나이고 표에 도달 기록이 있다는 데까지 증명했다. [고정 길이 비교로의 투영](../../notes/rivers/LeanFastMesh.md)을 통해 $g+1$에서 정시 도달 목록을 얻거나 태그마다 기록이 하나인 두 번째 표를 얻는다. [두 표가 동시에 있을 때의 통과](../Classification/General/PreSecond.lean)은 [두 번째 표의 합류](../Classification/General/PreFastMeet.lean)와 [성공 구간 전파](../Classification/General/PreFast.lean)를 사용해 `PreFast.Programs`로 줄였다. 이 가정의 목표인 `Families`를 [네 구간의 선택](../Classification/General/PreFamilyCommon.lean)으로 줄였다. [한 구간씩 목표 도달](../Classification/General/PreFamilyReach.lean)과 [마지막 구간의 높이 범위](../Classification/General/PreFamilySupply.lean)는 확인했다. [마지막 한 걸음](../Classification/General/PreFamilyInterval.lean)을 적용하려면 한 위상에 대해 차수가 변해도 같은 부족량을 얻어야 한다. 마지막 네 구간으로 [정확히 옮기는 식](../Classification/General/PreFamilyWords.lean)은 증명했다. `Sync.Choices`에서는 작은 차수와 자릿수를 골라 [네 구간](../Classification/General/PreFamilySeries.lean)의 끝값이 일치하고 $b^h$에서 선형 오차 이내임을 보인다. [실제 도달에서 역방향 식](../Classification/General/PreZeroLaunch.lean)과 [유한 판정](../Classification/General/PreInvCover.lean)은 완료됐다.
[추가 환원](../Classification/General/PreFamilyWindows.lean)으로 이 조건을 [`Sync.Select`](../Classification/General/PreWrapAgreement.lean)로 줄였다. 충분히 큰 $n$과 지정 위상에서 차수 $h$와 자릿수 $d$를 같은 쌍으로 선택한다. 바깥 네 구간의 마지막 갱신이 늦게 일어나고(`EndsLate`), 마지막 작은 구간의 부호 비교들이 같은 값에서 끝나야 한다(`Unison`). [늦은 갱신 뒤 상계](../Classification/General/PreWrapPeak.lean), [작은 거듭제곱으로 귀환](../Classification/General/PreWrapApproach.lean), [마지막 부호 비교의 추출](../Classification/General/PreWrapTrace.lean)은 증명했다.

[실패 그룹의 가격 차이](../Classification/General/PreWrapPrice.lean)는 모든 행에서 $14b/25$ 이하로 확인했다. [두 자리 질량 검사](../Classification/General/PreWrapUniform.lean)는 두 가중치와 자릿수 선택에 공통인 차수 하한을 준다. 시간 차이만 알 때에는 [한 칸을 더한 기간 검사](../Classification/General/PreWrapDuration.lean)를 쓴다.

[바깥 자릿수의 시간 조건](../Classification/General/PreWrapPair.lean)을 가정하면 늦은 갱신에 실패한 첫 두 구간에서는 도달이 각각 한 번이다. [다음 계수의 증인](../Classification/General/PreWrapWitness.lean)을 만들고 [마지막 기록과 남은 기간이 같으면 실패 자릿수도 같음](../Classification/General/PreWrapCharge.lean)을 증명했다. [전이 그래프의 기록 수](../../notes/rivers/LeanRecordCounts.md)에 대해 `FastGraph.balance`는 $N_{h+1}+Z_h\le N_h+u$를 증명했다. [두 높이의 선택](../Classification/General/PreChainSelect.lean)에 필요한 안쪽과 바깥쪽 개수 부등식을 공급했다. [바깥쪽 개수 상계](../Classification/General/PreGraphOuter.lean)와 [실제 행의 수치 자료](../Classification/General/PrePricesLookup.lean)를 연결했다. $Z_\ell\le u$인 차수에서 [안쪽 구간의 합류](../Classification/General/PrePricesSelect.lean)를 사용한다. [자료 생성기](../../notes/rivers/emit_window_prices.py)는 `--check`로 대조한다.

안쪽 여섯 구간에서 [두 높이 범위의 합류](../Classification/General/PreInsideMeet.lean)와 [접두부를 바꿔 합류를 강제하는 정리](../Classification/General/PreInsideJoint.lean)를 증명했다. [다섯 자리 접두부](../Classification/General/PreExtractPrefix.lean)를 사용한 여섯 구간의 [정확한 식](../Classification/General/PreExtractMove.lean)과 [종료 위상의 일치](../Classification/General/PreExtractPhase.lean)도 확인했다.

## 완료한 단위 직선의 시작값

[PreBridge.images와 starts](../Classification/General/PreBridgeHit.lean)가 각각 `PreNearby.Images`와 `SparseStarts`를 증명했다. [기록에서 출발하는 경로](../Classification/General/PreBridgeLaunch.lean)는 차수 $k$에서 시계 1 또는 2의 상대 높이가 $k$ 이상이면 이후에도 성공한다. 미달 기록에서는 시계 1의 나머지류가 충분히 크면 모두 성공한다. 일찍 도달한 기록은 낮은 자릿수를 고정해 [시계 2의 상](../../notes/rivers/LeanImageNet.md)을 만든 뒤 [근방 합류](../../notes/rivers/LeanLocalLaw.md)를 적용했다. 이 증명에 새 수치 표는 필요 없다. `Classification.Native.unit_images`가 기존 가격과 속도 표를 공급한다.

## 완료한 마지막 갱신

**마지막 갱신의 가능한 값**을 [`Outer.finite_end`](../Classification/General/PreOuter.lean)로 제한했다. [정수 차수 선택](../Classification/General/PreScale.lean)은 임의로 큰 차수를 [LastReset 식 (3)](../../notes/comparison/LastReset.md)에 맞게 고른다. 마지막 음수 입력에서 $w=(b-4)b^H+X$의 값이 높이 구간에 걸쳐 유계 개수만 발생하고 범위를 만족함을 [긴 단어의 마지막 도달](../Classification/General/PreLongLaw.lean)과 [짧은 부호 비교](../Classification/General/PreResetInnerLaw.lean)로 증명했다. 짧은 비교의 네 계수는 원고의 $g+7$부터 $g+4$ 대신 $g+3$부터 $g$까지로 내렸다. 그 뒤의 [일차식](../Classification/General/PreAffine.lean)과 [높이 선택](../Classification/General/PreSelect.lean)은 증명했다.

[안쪽 구간의 통과](../Classification/General/PreInnerFinite.lean)는 기존 증서에서 도출했다. `ShiftControl`에서 비교 차수는 임의로 큰 한 차수를 선택하면 충분하다. [해설](../../notes/rivers/LeanPreHold.md)에 원고와 Lean에서 사용한 상수와 표의 차이를 정리했다.

## 검사

`generalization/all_bases/lean`에서 `./check-prehold.ps1 -Refresh -Jobs 2`를 실행하면 공통 조기 도달, 역상 검사와 최종 정리를 함께 확인한다. 기존 집계가 있으면 `-Refresh`를 생략할 수 있다. `./check-witness.ps1 -CheckInputs -Jobs 2`는 [입력 생성기](../../notes/comparison/emit_witness.py)로 원점 목록도 대조한다. [지연 부등식 생성기](../../notes/comparison/emit_predelay.py)는 `python -B ../notes/comparison/emit_predelay.py --check`로 확인한다.
