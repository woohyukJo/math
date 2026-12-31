# 11~127진법의 정지 이후 판정

**정지 이후 판정의 결론**은 [SeedData](../Classification/Native/SeedData.lean)의 `Classification.Native.Post.via_starts`다. 비교 가정은 `ForBase b Starts` 하나다. 400개 순환의 공통 조기 도달과 아래 405개 요청의 낮은 계수 조기 도달을 공급해야 한다. 이 조건을 더 줄인 최신 결과는 [조기 도달 인계](Early.ko.md)에 있다. 아래 표와 각 단계의 입력은 중간 정리의 가정이다.

[StartCriterion](../Classification/General/StartCriterion.lean)의 `Physical.Post.meet_of_starts`는 11~127진법에서 임의의 음이 아닌 이동량에 대한 합류 판정을 준다. **조건부** 정리다. 입력에는 실제 두 강의 움직임에 대한 가정이 없다. 다음 세 가지는 기울기별 가격과 정지 직후의 점화식에 관한 가정이다.

| 입력 | 의미 | 검증 상태 |
|---|---|---|
| `PeakBatch.Peaks` | 표의 하한보다 한 단위 아래에서 시작 높이에 선형인 상계 | [높이 검사](Peaks.ko.md)의 네이티브 집계로 전체 충족 |
| `OrderedCharge.Batch.Speeds` | 기울기 $b$인 직선의 계수 하한 | [속도 검사](Speed.ko.md)의 두 표를 합쳐 전체 충족 |
| [`Physical.Post.Starts`, `WideEnds`](../Classification/General/StartCriterion.lean) | 공통 조기 도달과 낮은 계수에서의 조기 도달, 폭 3일 때의 두 끝점 중 하나에 도달한다는 성질 | `Starts`가 남고 `WideEnds`는 조기 도달과 검증된 수치 자료에서 도출 |

## 실제 궤도에서 비교 점화식으로

[HoldTest](../Classification/General/HoldTest.lean)의 마지막 조건을 정지 다음 군의 정보만으로 처리한다. 입력 시계와 상태의 상위 자릿수를 옮기면 계수가 정확히 $a$가 되도록 $q=C+j-a$를 잡는다. $P=b^h$, $Q=b^{h-1}$이다.

1. 마지막 정지가 시각 $qQ$ 이전 또는 그 시각에 일어나면 [조기 출발](../Classification/General/SimpleLaunch.lean)의 `Kit.endpoint`를 쓴다.
2. 더 늦은 경우 [`SiteTiming.arrival_of_end`](../Classification/General/LateTail.lean)가 마지막 비음수 구간을 옮긴다. 시작점은 정지 직후 또는 마지막 음수 입력 바로 뒤다. 조기 출발과 이 경우에 같은 $q$를 쓴다.
3. [`SplitAt`](../Classification/General/PostHold.lean)은 실제 강의 출발점과 무관하다. 높이 $bh$ 이하에서 양의 시각에 들어온 비음수 비교 구간이 $nQ$까지 $P$ 아래에 있으면, 끝값은 $wQ+Kh$ 이하이거나 $nQ-\ell Q-3(b-1)h/2$ 이상이어야 한다. 여기서 $n=b-q$, $\ell=a-d$이며 $d$는 해당 군의 하한이다.
4. [OutputTests](../Classification/General/OutputTests.lean)는 두 결론을 다음 블록의 오른쪽과 왼쪽 진입으로 변환한다. 양쪽 시작점에 대해 모든 충분히 큰 높이가 되므로 공차 1의 등차수열을 쓴다.

## 정확히 필요한 비교

[DirectRoster](../Classification/General/DirectRoster.lean)의 `checked`와 `counts`는 공리 없이 계산된다. 400개 순환의 1,278그룹 중 블록 2 또는 실제로 존재하는 상위 블록에서 더미 라벨 $b$가 삭제된 경우만 검사한다. 그룹 번호는 **정지 전** 번호이고 아래 가정은 그 후속 군에 적용한다.

- 폭 1인 1,094건은 $a=d,\ell=0$이다. 689건은 $d=C$라 공통 조기 도달로 충분하다. 나머지 405건은 각 군에서 더 낮은 계수의 조기 도달도 필요하다.
- 폭 3인 29건은 $a=C=d+1,\ell=1$이다. 조기 도달은 공통 가정에서 나오며 큰 쪽 끝점에 한 칸의 여유가 있다.
- 블록 1의 왼쪽 폭이 커져야 하는 경우를 전수 검사했다. 한 군 또는 두 군 뒤에서 $C-1$을 지원하는 증명이 위의 요청에 이미 포함되어 있다. 별도 조기 도달 표는 필요 없다.

## 폭 1의 끝점 가정 제거

[영문 증명](../../notes/rivers/TerminalGap.md)과 [Lean 정리](../Classification/General/OrdinaryExit.lean)는 폭 1인 1,094건의 끝점 대안을 조기 도달과 기존의 두 상계에서 유도한다. [계수 이동](../Classification/General/LowerTiming.lean)을 통해 0번 블록의 기존 시간 검사를 함께 쓴다. 충분히 큰 차수에서 아슬아슬하게 놓친 부족량이 존재한다면 같은 차수의 마지막 두 칸에서 각각 한 단계 낮은 후보가 나온다. [유한 덮개](../Classification/General/MissCover.lean)로 이 두 관계가 양립할 수 없음을 보였다. 원래의 `Comparisons`에서 새 정리를 통해 자동으로 공급하는 필드는 `ordinary`다.

## 폭 3의 질량 부등식

[기초 정리](../Classification/General/DigitBand.lean)는 두 고정된 시각 사이의 베르누이 질량으로 첫 도달을 배제한다. [두 가중치](../Classification/General/WidePrice.lean)의 정수 부등식은 43~127진법에서 커널로 검사했다. [표와의 연결](../Classification/General/WideRoster.lean)의 `wide_facts`에 따라 29건 모두 이 범위에 있고, 기울기 $b$의 계수는 $C+5$ 이상이다. `WideUnits.cuts`는 낮은 계수 $C-1$에서 기울기 1인 직선을 배제하면 두 부등식이 적용됨을 보인다. 이 배제는 아래 7차 손실로부터 도출했다.

[지연 상계](../../notes/rivers/WideDelay.md)의 [Lean 귀납](../Classification/General/WideDelay.lean)은 두 부등식에서 임의의 늦은 시작점에 대한 높이 상계를 얻는다. 시각 $b^{k+1}$까지의 높이는 $2b^k$ 미만이다. 지연 조건은 초기 높이 $F$에 대해 시작 시각이 $U(F+1)^2$ 이상인 것이다.

## 두 폭의 통합

[공통 하강](../Classification/General/OrdinaryExit.lean)의 `split_pace`는 마지막 구간에 남는 시간이 $b^{k+1}$ 이하일 때, 지연 상계에 $Wb^k$를 추가하는 것을 허용한다. $W=0$은 기존 증명이고 $W=2$가 폭 3이다. [폭 3의 적용](../Classification/General/WideExit.lean)에서는 큰 쪽 끝점의 여유를 한 칸에서 0으로 줄여도 된다. 작은 쪽도 선형 오차 없이 $3Q$ 이하이다.

`Classification.Native.Post.via_units`의 남은 비교 가정은 `Starts`와 `WideUnits`다. 후자는 29건에서 낮은 계수의 기울기 1 직선이 없다는 명제다. 11~42진법의 `through42`에는 `Starts`만 남는다. [한 위상 손실 논증](../../notes/rivers/SinglePhaseLoss.md)과 연결할 때 Lean의 `Realizes`가 유한 구간의 근사로 정의된다는 점에 유의한다.

## 한 위상의 손실로 충분한 이유

[네 자리 정밀도의 논증](../../notes/rivers/UnitWitness.md)으로 [한 위상 손실에서 직선 배제까지](../Classification/General/UnitWitness.lean)를 증명했다. 엄격하게 선택된 기울기나 무한 궤도에 관한 정리를 거치지 않는다. `Classification.Native.Post.via_losses`는 `Starts`와 [WideLosses](../Classification/General/UnitCriterion.lean)를 가정한다. 후자는 각 표시 군에서 모든 충분히 큰 차수마다 단 하나의 위상이 목표를 놓치고, 마감에 남아 있으면 높이가 목표의 절반 이하라는 조건이다. 위상은 차수마다 달라도 된다. 이 손실은 아래 7차 검사와 전파로 얻는다.

[손실 전파](../Classification/General/UnitPropagate.lean)의 `eventually_persistent`는 충분히 큰 차수에서 손실 위상이 한 번 나타나면 그 뒤 모든 차수에서 나타남을 보인다. 따라서 `Native.Post.via_often`은 임의로 큰 차수에서의 손실만 가정한다. [초기값에서 출발하는 별도 귀납](../Classification/General/LossCriterion.lean)의 `from_seed`는 7차부터 적용하려면 첫 구간과 마지막 구간의 전파 조건을 7차부터 모두 요구한다. 위 정리는 7차가 충분히 크다고 보장하지 않는다.

## 7차부터의 수치화

`Native.Post.deadlines`는 폭 3의 29건에서 $n\ge7$인 모든 차수에 대해 초기 높이가 $(b-1)\max(16,n+1)$ 이하이면 $P/b+P/b^2$까지 $P=b^n$에 도달하지 못함을 증명한다. [검사 자료](../Classification/General/UnitPrice.lean)는 기존 일의 자리 증서와 43·46진법의 보조 증서 두 개다. 이 결과는 첫 도달 시각의 하한이며 이후에 생기는 초과량과 초기 손실을 따로 다뤄야 한다.

[전파 조건의 명시적 분할](../Classification/General/UnitSeven.lean)에서 `Native.Post.from17`은 29건 모두에 대해 17차부터 전파를 검사했다. [블록 크기](../Classification/General/UnitDepth.lean)를 차수에 맞춰 늘리면 이미 확인한 높이 자료를 다시 쓸 수 있다. 7~16차에는 재출발 상한 $16(b-1)$, 경계 상한 $17(b-1)$인 동일한 네 자리 조건 `Short`가 충분하다. `Native.Post.from7`은 `Short`와 7차의 초기 손실 `Seed`로부터 모든 큰 차수의 손실을 유도한다.

## 네 자리 창의 검증

[검사기](../Classification/General/UnitEval.lean)는 두 자리 구간을 직접 따라가거나 모든 나머지에서 확인한 공통 조건을 쓴다. [건전성](../Classification/General/UnitCover.lean)은 29개 그룹의 모든 위상, 중간 재출발, 하위 계수, 마지막 구간에서 필요한 더 강한 복귀를 포함한다. [결합 정리](../Classification/Native/UnitData.lean)의 `transfer7`은 7차부터 추가 조건 없이 전파를 준다. `via_seeds`에는 `Starts`와 29개 초기 손실 `WideSeeds`만 남는다. 7차에 필요한 손실은 위상 하나에서 초기 높이 $16(b-1)$ 이하인 모든 진입이 목표 $b^7$에 도달하지 못하고 마감까지 남아 있으면 높이가 $b^7/2$ 이하라는 조건이다.

## 7차 초기 손실과 재현

[초기 검사](../Classification/General/SeedCover.lean)가 29개 요청 모두에 대해 진법, 순환, 위상, 낮은 계수와 네 자리 증서를 대응시킨다. [이산 경로](../Classification/General/SeedScan.lean)와 [늦은 진입](../Classification/General/SeedLate.lean)을 나눴다. 108진법은 위상 2와 3에서 네 자리 전체 상계로 처리했다. 127진법은 [32개 구간 계산](../Classification/General/SeedLong.lean)과 [전 구간의 연결 증명](../Classification/General/LongCell.lean)을 썼다. [영문 해설](../../notes/rivers/UnitWitness.md)에 구체적인 수식을 기록했다.

`generalization/all_bases/lean`에서 다음과 같이 검사한다.

```powershell
./check-general.ps1 -Threads 2
./check-seeds.ps1 -Jobs 3
```

두 번째 명령은 기존 수치 집계가 필요하다. 새 환경에서 `./check-seeds.ps1 -Jobs 3 -Refresh`를 실행하면 높이·속도·블록·네 자리 검사까지 거슬러 올라간다. 이때 캐시가 없으면 상당한 시간이 든다. `-Status`는 진행 기록을 출력한다. `-Parts '0,1'`은 선택한 묶음만 실행하므로 전체 결합을 확인하려면 마지막에 `-Parts` 없이 실행한다. 네이티브 결합 정리의 공리는 `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`이다.
