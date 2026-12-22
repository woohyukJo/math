# 4진법 이후의 증명 경로

**2진법부터 10진법까지는 모든 이동량에서 합류 판정을 Lean으로 증명했다.** 임의 진법에서는 같은 비영 나머지를 가진 시작점 두 개가 항상 합류하는지 아직 모른다. 전 진법에서는 언제 모든 강이 하나가 되는지, 어느 시작점들이 0번 강에 속하는지까지 Lean으로 증명했다. 아래는 연구 기록의 흐름을 정리한 안내서다. 영문 증명 원문과 [전체 색인](notes/README.md)을 함께 참조하면 된다.

## 1. 세 가지 질문을 구별한다

진법 $b$에서 자릿수 합을 $s_b(x)$라 하고 $T_e(x)=x+s_b(x)+e$로 둔다. 원래 강은 $e=0$이다. $e$는 고정한 음이 아닌 정수이고, $x\ge0$, $x+e>0$인 시작점만 다룬다. 두 강이 **합류한다**는 말은 서로 다른 횟수로 진행해서라도 같은 수에 도달한다는 뜻이다.

$b-1=2^\alpha m$에서 $m$은 홀수다. 법 $m$에서 $x+e$의 나머지를 계속 두 배로 만드는 순환을 **라벨**, 그 안의 개별 나머지를 **위상**이라 부른다. 이는 $T_e(x)+e\equiv2(x+e)\pmod{b-1}$에서 나온다.

| 질문 | 도달한 결론 | 근거 |
|---|---|---|
| 모든 강이 하나가 되는 진법은 무엇인가? | 정확히 $m=1$, 즉 $b=2^\alpha+1$이다. | [통합 Lean 증명](classification/lean/HANDOFF.md) |
| 어느 시작점들이 0번 강에 속하는가? | 모든 진법에서 정확히 $m\mid x+e$인 시작점들이다. | [손증명](zero_cycle/AlignedZero.md) · [Lean 정리](classification/lean/Classification/Basin.lean) |
| 임의의 두 강이 같은 라벨이면 항상 합류하는가? | 다른 라벨끼리 만날 수 없다는 방향은 일반적으로 성립한다. 같은 라벨이면 충분하다는 방향은 일부 진법과 순환에서 성립한다. | [4진법 완결](사진법/stride_two/BaseFour.tex) · 아래의 개별 결과 |

2·3·5·9진법과 17 이상인 $2^\alpha+1$ 계열은 첫 질문의 충분조건에 함께 들어간다. 이들 개별 증명 중 일부는 4진법이 끝나기 전에 이미 나왔다. 4진법 이후에는 이들을 통합하고 0번 강 정리를 확장했다. [통합 Lean 프로젝트](classification/lean/HANDOFF.md)에는 모든 진법의 나머지 정렬, 8·10진법에서 정확히 세 강이 존재한다는 정리, [네 블록에 대한 조건부 환원](notes/all_bases/common/LeanBlocks.md)도 추가했다. [공리 보고](classification/lean/axioms.txt)에는 조건부 정리도 포함된다. 6·7·8·10진법에서는 필요한 유한 부등식까지 커널로 검증했다.

## 2. 개별 진법에서 실제로 줄어든 수

$R_b(e)$는 합류류의 개수다. 아래의 ‘대표’는 증명에서 고른 공통 위치 부근의 시작점이다. 같은 나머지의 임의의 작은 정수로 바꾸어도 된다는 뜻은 아니다.

| 진법 | 법 $m$에서의 순환 | 현재 결론 | 마지막 과제 |
|---|---|---|---|
| 4 | $0$과 $(1,2)$ | 정확히 2개. Lean 완료 | 없음 |
| 6 | $0$과 $(1,2,4,3)$ | 정확히 두 합류류. $5$의 배수 여부로 판정 | [영문 증명](notes/base06/LeanSixComplete.md)과 [Lean 검증 완료](classification/lean/Classification/Six/Complete.lean) |
| 7 | $0$과 $(1,2)$ | 정확히 두 합류류. $3$의 배수 여부로 판정 | [영문 증명](notes/base07/LeanSevenComplete.md)과 [Lean 검증 완료](classification/lean/Classification/Seven/Complete.lean) |
| 8 | $0$, $(1,2,4)$, $(3,6,5)$ | 정확히 3개. [Lean 완료](classification/lean/Classification/OctalComplete.lean) | 없음 |
| 10 | $0$, $(3,6)$, $(1,2,4,8,7,5)$ | 정확히 3개 | [전체 판정과 개수](notes/base10/LeanDecimalComplete.md) Lean 완료 |

- **6진법.** [첫 상계](notes/base06/SixSigned.md) 뒤에 [큰 올림의 위치 선택](notes/base06/SixCarry.md)과 [접두부 제거](notes/base06/SixIntervals.md)를 연구했다. 현재 경로는 [첫 통과 시각](notes/base06/SixFirstExit.md)과 [두 진입값의 고정](notes/base06/SixLaunch.md)이다. $h=6^l+11$, $P=6^h$, $Q=P/6$, $d=P-5h-4$로 잡으면 충분히 큰 $l$에서 두 대표는 $T_d$의 $(Q+1)P-10$과 $(Q+1)P-8$로 환원된다. 비교 좌표는 9와 7이다. 7 쪽은 속도 6의 정확한 주기적 변위가 확인됐다. [9 쪽의 진행 하계](notes/base06/SixHalf.md), [통과 비용](notes/base06/SixWindows.md), [마지막 합류](notes/base06/SixMeeting.md)를 이어 두 걸음 차이를 얻었다.
- **7진법.** [초기 논증](legacy/base07/Seven.md)의 부호 상태 집합 계산을 [짧은 상계 비교](notes/base07/SevenHand.md)로 바꾸었다. 결론은 같은 상계 3이다. 이어 [두 위상이 기준선에 다르게 반응하는 경우](notes/base07/SevenDelay.md)를 무한히 큰 척도에서 구성했다. [실제 궤도](notes/base07/SevenSeparation.md)에서는 같은 라벨에서 처음 2만큼 떨어진 두 점이 $R$걸음 뒤 $(6/7-o(1))R$ 이상 벌어질 수 있다. 바로 그때 [큰 올림을 배치](notes/base07/SevenFirstMeeting.md)하면 $R$회와 $R+1$회에 처음 만나게 할 수 있다. 주위 41개 연속 정수 중 0번 라벨 밖의 점도 같은 합류점을 지난다. [다른 배치](notes/base07/SevenLaunch.md)에서는 $P=7^h$일 때 첫 구간 왼쪽에서 약 $(6h)^2$만큼 떨어진 위치로도 한쪽에만 행 반복을 일으켜 한 걸음 차이로 합류시킬 수 있다. 이후 [첫 통과 시각](notes/base07/SevenExit.md) $P-228,P-186$의 차이를 이용해 [길이가 커지는 구간의 합류](notes/base07/SevenTerminal.md)까지 얻었다. [직전 블록](notes/base07/SevenPenultimate.md)을 붙이면 입구에서 허용하는 범위가 $P/7+48h$까지 늘어난다. [네 블록 논증](notes/base07/SevenMeeting.md)은 여기에 앞의 두 블록을 더 붙여 임의의 시작점까지 포괄한다.
- **8진법.** 접미부 안에서 자릿수 합이 한 번 낮아지도록 정한 뒤, 큰 올림이 일어나는 경계에서 더하는 상수를 바꾼다. 순환마다 별도로 잡은 연속 250개 정수의 구간에서 해당 라벨의 세 위상을 모두 합친다. 경계 뒤의 추가 걸음 수는 $(3,6,5)$ 순환에서 $8,3,1$의 세 값이고 $(1,2,4)$ 순환에서 $26,7,0$의 세 값이다. [검산 코드](notes/base08/verify_eight_terminal.py)로 확인했다. [첫 통과 정리](notes/base08/EightExit.md)와 [유한 검사](notes/base08/verify_eight_exit.py)를 붙여 $P=8^h$의 제곱을 폭으로 하는 블록 입구에서 $7h+o(h)$까지의 구간으로 확장했다. 그 [앞 블록](notes/base08/EightGate.md)까지 붙이면 입구에서 $P/8+49h$까지 허용된다. 이제 [네 블록 논증](notes/base08/EightCycle.md)으로 실제 순환 $(3,6,5)$의 모든 강을 이 범위까지 보낼 수 있다. 비교 좌표가 원래 나머지의 음수이므로 이 증명의 비교 순환은 $(1,2,4)$이다. 실제 순환 $(1,2,4)$에 대해서는 [계수 4의 블록](notes/base08/EightFourth.md)에서 입구의 뒷부분 $49/64$를 처리했다. 시작점의 자연밀도에 대한 수치가 아니다. [계수 5 블록](notes/base08/EightFifth.md)의 시계 $2Q$에서 비교 좌표가 $4L$ 이하이거나 $6L-35(h-2)$ 이상이면 합류시킬 수 있다. 여기서 $Q=P/8,\ L=P/512$이다. [중간 구간에 남는 데 필요한 조건](notes/base08/EightTiming.md)은 $R=P/64$일 때 $R+O(h)$와 $Q+2R+O(h^2)$의 두 시점에 모두 행이 반복되는 것이다. [지연 상계](notes/base08/EightLag.md)로 이 경우에 필요한 $w_{2R}>7R$을 배제했다. [기존 손증명](notes/base08/EightMeeting.md)과 [최종 Lean 증명](notes/base08/LeanCubic.md)은 두 비영 순환을 모두 다룬다.
- **10진법.** [3과 6의 합류](notes/base10/DecimalThree.md)를 증명한 뒤 [일반 시계](legacy/base10/DecimalUnits.md)로 나머지 여섯 대표를 얻어 전체 상계 8을 증명했다. 이어 [두 칸씩 가는 시계](legacy/base10/DecimalPairs.md)로 $9\mid X+e$인 공통 $X$에서 $(X+1,X+2)$, $(X+4,X+8)$, $(X+7,X+5)$를 각각 합쳤다. 이때 실제로 전체 상계가 8에서 5로 줄었다. 남은 대표는 $X+1,X+4,X+7$이다. 별도의 [두 번의 자릿수 합 변화](notes/base10/DecimalTerminal.md)를 이용하면 특정 구간에서 단위원 여섯 위상이 모두 합류한다. [첫 통과 정리](notes/base10/DecimalPassage.md)는 큰 블록의 입구에서 $9h+o(h)$까지의 구간을 처리한다. [계수 3 블록](notes/base10/DecimalGate.md)을 붙이면 $P/10+81h$까지 허용한다. [계수 4의 통과 시간 하계](notes/base10/DecimalWindow.md)도 얻었다. [이른 통과](notes/base10/DecimalEarly.md)와 [늦은 통과](notes/base10/DecimalSpeed.md)를 나눠 [전체 합류](notes/base10/DecimalMeeting.md)까지 연결했다. 두 번의 자릿수 합 변화를 거치면 남은 시간 $u$가 비교 위상 $p$에 대해 $2^u\equiv p\pmod9$를 만족한다. 이 경로에서는 앞서 구한 세 대표를 따로 연결할 필요가 없다.

같은 횟수로 진행해서 만난 두 점은 처음부터 법 $m$에서 같은 위상이어야 한다. 다른 위상끼리는 합류하려면 걸음 수가 달라야 한다. [위상 대칭성](notes/all_bases/common/PhaseSymmetry.md)은 특정한 위상 선택법만 반복하면 7진법과 10진법에서 이 한계를 넘을 수 없는 이유를 설명한다. 실제 강이 영원히 갈라진다는 주장은 아니다.

## 3. 같은 상계를 증명하는 여러 경로

큰 접두부를 지나가면 그 자릿수 합이 잠시 일정한 덧셈 상수로 작용한다. 먼저 비교 점화식으로 필요한 위상들을 골라 작은 구간에 보내고, 그 뒤 같은 나머지끼리 합친다. 두 번째 단계가 여러 번 개선됐다.

| 경로 | 마지막에 같은 나머지를 합치는 방식 | 용도 |
|---|---|---|
| 초기 부호 귀납 | 큰 매개변수를 단계적으로 내리고 작은 출발 사례에서 합류를 확인한다. | [6진법](notes/base06/SixSigned.md) · [10진법의 짝짓기](legacy/base10/DecimalPairs.md)처럼 특정 상수의 작동을 보일 때 여전히 유용하다. |
| 두 번 축소 | 두 접두부를 떼어 낸 뒤 거의 모든 덧셈 상수가 통한다는 정리를 쓴다. | [TwoDescents](notes/all_bases/common/TwoDescents.md) |
| 한 번 축소 | 남은 구간을 올림 경계에 걸쳐 접도록 상수의 자릿수를 정한다. | [ChosenDrift §5](notes/all_bases/rivers/ChosenDrift.md) |
| 축소 생략 | 처음 생긴 구간 전체를 처리할 수 있는 상수를 직접 만든다. | **현재 상계를 읽는 권장 경로**는 [MovableClock §§1–5](notes/all_bases/common/MovableClock.md)와 [PowerDrift](notes/all_bases/rivers/PowerDrift.md)를 잇는 [DirectEnding](notes/all_bases/common/DirectEnding.md)이다. |

마지막 세 경로는 같은 진법별 상계를 유지하면서 증명 단계를 줄였다. 여기서 ‘축소 생략’은 마지막 부호 점화식의 매개변수에 관한 말이다. 앞부분의 상계와 탈출 조건은 진법별로 확인해야 한다.

## 4. 모든 진법에 적용되는 손증명

### 실제 강에 대한 결론

| 결과 | 정확한 범위 | 남는 한계 |
|---|---|---|
| [시작점의 밀도](notes/all_bases/rivers/LocalMeeting.md) | 고정된 간격 $g>0$에 $m\mid g$이면 $x,x+g$가 같은 시각에 만나는 $x$의 자연밀도는 1이다. | 특정한 예외 쌍을 배제하지 못한다. |
| [합류류 개수](notes/all_bases/rivers/SparseClocks.md) | [기존 결과](notes/all_bases/rivers/SparseBoundary.md)를 강화해 고정 이동량에서 $R_b(e;X)=o((\log_b^*X)^\epsilon)$을 모든 $\epsilon>0$에 대해 얻었다. | 전체 합류류가 유한하다는 결론은 아직 없다. |
| [상수의 밀도](notes/all_bases/rivers/RandomDrift.md) | 같은 위상의 두 출발점을 먼저 고정하면 거의 모든 양의 덧셈 상수에서 같은 시각에 만난다. | 미리 지정한 상수에 자동으로 적용되지는 않는다. |
| [상수의 직접 구성](notes/all_bases/rivers/PowerDrift.md) | 충분히 큰 $J$에서 $J\le d<2J$인 상수 하나로 $[0,J^{1/16384}]$ 전체를 법 $m$에서 같은 나머지끼리 동시에 합친다. $d\bmod(b-1)$도 지정할 수 있다. | 서로 다른 위상을 합치려면 추가 논증이 필요하다. |
| [시간 전체의 지연](notes/all_bases/comparison/AllTimeLag.md) | $P=b^h$, $B=qP$, $d=B-(b-1)h+O(1)$일 때 실제 강이 기준선 $nB$보다 얼마나 뒤처질 수 있는지 제한한다. $O(h)$의 시작점에서 처음 한 행 앞서는 시각 $\tau$는 $\log_b(q\tau/P)=h^{1/2+o(1)}$을 만족한다. | 두 강이 각각 언제 합류하는지까지 정하지는 않는다. |

### 합류 증명에 필요한 보조정리

여기서 시계는 비교식 $w'=w+s_b(w)+a-s_b(t)$에 들어가는 정수 $t$다. 실제 강의 위치를 일정한 폭의 행으로 나누면, 보통 한 걸음에 한 행이 진행된다. 한 행을 반복하거나 건너뛰면 두 강의 상대적인 걸음 수를 바꿀 수 있다.

- [선형 상계](notes/all_bases/comparison/LinearComparison.md)에서 [한 구간의 반복 횟수 상계](notes/all_bases/comparison/BoundedRepetitions.md)가 나온다. 보폭이 고정되어 있으면 반복 횟수의 상한은 지수 $h$에 의존하지 않는다.
- [자릿수 순서 뒤집기](notes/all_bases/comparison/BalancedPrefixes.md), [역방향 상계](notes/all_bases/comparison/AnyStride.md), [복귀 시간](notes/all_bases/comparison/SquareRootReturn.md)은 시계 비용이 거꾸로 들어가는 점화식의 최대치와 복귀 길이를 다룬다.
- [극한 궤도](notes/all_bases/comparison/LimitPaths.md)와 [임계 속도](notes/all_bases/comparison/CriticalSpeed.md)는 진법의 거듭제곱인 기울기가 등장하는 조건을 보인다. [마지막 통과 시각](notes/all_bases/comparison/DepartureTimes.md), [통과 비용](notes/all_bases/comparison/CrossingCost.md), [로그 오차](notes/all_bases/comparison/LogarithmicError.md)는 이를 실제 유한 구간 추적에 연결한다. 6진법의 최근 진전이 이 경로를 쓴다.

### 조건부 환원과 주기별 연구

[FiniteReduction](notes/all_bases/common/FiniteReduction.md)과 [FinitePairs](notes/all_bases/common/FinitePairs.md)는 필요한 유한 검사를 통과한 진법에서 합류류 수를 제한한다. 모든 진법에서 그 검사가 성공하는지는 열려 있다. [주기 2](notes/all_bases/comparison/OrderTwoReturn.md), [주기 2∼6](notes/all_bases/comparison/ShortCycles.md), [전형적인 나머지](notes/all_bases/comparison/TypicalCycles.md), [같은 주기에서 다른 거동](notes/all_bases/comparison/SparseCycles.md)은 비교식의 조건을 연구한다. 주기만 같다고 동일한 탈출 규칙을 쓸 수는 없다.

## 5. 현재 연구의 초점

### 임의 진법의 일반 증명

[통합 정리](classification/lean/Classification/ThroughTen.lean)와 [독립 명세](classification/lean/Audit.lean)에서 모든 $2\le b\le10$과 모든 $e\ge0$에 대한 합류 판정을 증명했다. 임의 진법에서는 법 $b-1$의 같은 비영 나머지로 시작하는 두 경로의 합류만 보이면 충분하다. [기존 환원](classification/lean/Classification/Cycles.lean)에 의해 이 명제는 일반 추측과 동치다.

**[복귀 구간으로 개선한 밀도 문턱](notes/all_bases/rivers/ReturnWindows.md)**은 $4/(b-1)$이다. 이전의 [이웃쌍 계산](notes/all_bases/rivers/NeighborThreshold.md)에 한 위상에서 출발해 같은 위상으로 돌아온다는 조건을 더했다. $b^h$ 미만에서 $x,x+m$이 서로 다른 횟수로도 만나지 않는 쌍의 수를 $b^h$로 나눈 값을 $p_h$라 하자. 순환 $\mathcal R$의 합류류 수가 $q_{\mathcal R}$이면
$$
 \liminf_{h\to\infty}h p_h \ge \frac{2}{b-1}
 \sum_{\mathcal R:\,q_{\mathcal R}\ge2}q_{\mathcal R}.
$$
따라서 $\liminf h p_h<4/(b-1)$이면 그 진법과 이동량의 추측이 성립한다. 각 순환에서 위상 하나씩만 택해 검사해도 되는 별도 조건도 있다.

**[한 걸음 구간의 대표성](notes/all_bases/rivers/CutColors.md)**을 증명했다. 위치와 이동량에 명시한 상한 아래에서 거의 모든 $x$에 대해 $[x,T_e(x)]$의 양 끝을 조금 잘라내도 $T_e(x)$ 이하에서 나타난 모든 합류류가 남는다. 이에 따라 각 높이 $h$에서 이동량 $d=h$만 사용하는 충분조건을 얻었다. $b^h/2$에서 $b^h$ 사이에 있는 길이 $O_b(h)$의 검사 구간 중 양의 비율에서 특정 순환이 $b^{h+1}$을 처음 넘거나 도달할 때 출구가 하나임을 무한히 많은 높이에서 보이면 된다. 이 조건을 모든 순환에 대해 증명하는 일은 남아 있다.

**[공통 유한 출구 검사](notes/all_bases/rivers/ExitCertificate.md)**는 모든 진법에 같은 식을 적용한다. $d=256$을 사용한 두 알고리즘이 $2\le b\le64$의 입력 40,832개, 순환 210개에서 일치했다. 이에 따라 $0\le e\le255$에서 두 시작점이 모두 $(b M_{255-e}+1)b^{4\lceil\log_b256\rceil+4}$ 이하이면 합류 판정이 성립한다. $M_j$는 [한 걸음 초과량의 극값](notes/all_bases/rivers/SparseBoundary.md)에 정의된 정수다. 이 결과는 유한 계산과 손증명을 결합한 것으로, 시작점 상한을 없앤 Lean 결과는 10진법까지다.

**[시간 하한](notes/all_bases/rivers/ExitTimeScale.md)**과 [빠른 합류의 필요조건](notes/all_bases/rivers/FastScale.md)도 얻었다. 주기 $\ell$인 한 순환에서 $d$ 미만의 모든 해당 시작점이 공통 위치에 도달하는 데는 적어도 $(2\ell/(b-1)-o(1))d/\log_b d$걸음이 필요하다. $O_b(d/\log_b d)$걸음으로 가능하려면 $d$의 유계 배수에 최댓값 숫자가 길게 연속되어야 한다. 더 긴 시간 뒤의 합류를 배제하는 결과는 아니다.

**[모든 구간에서의 균일 합류 추정](notes/all_bases/rivers/UniformWindows.md)**은 구간 위치나 이동량의 크기 제한 없이 길이 $L$인 구간에서 고정 간격 $m$의 같은 시각 합류 실패 비율을 $O_b((\log\log L)^{-1/14})$로 제한한다. 따라서 $p_h\ll_b(\log h)^{-1/14}$까지 확보했다. $1/h$ 크기까지는 차이가 남는다. 한편 희소한 시각마다 기록된 점들을 조금 더 진행시키면 기존 합류류 개수 상계에서 $(1+\log(1+\log(1+H_X)))^{1/14}$만큼 더 나눌 수 있다.

**[여러 구간의 동시 합류](notes/all_bases/rivers/SimultaneousIntervals.md)**에서는 서로 멀리 떨어진 여러 시작 집합에 하나의 이동량을 골라 각 집합 안의 같은 위상을 동시에 합쳤다. 첫 출력의 폭과 시작점 자릿수에 조건이 있다. [자릿수 조절](notes/all_bases/rivers/ClusterSwitches.md)로 뒤에 처리하는 집합이 앞에서 얻은 합류를 깨뜨리지 않게 했다. [고정 이동량에서의 적용](notes/all_bases/rivers/FrequentIntervals.md)에서는 처음 여러 시각에 정수 오차를 허용해도 이후 위상에 따라 합쳐지는 구간이 얼마나 자주 생기는지 증명했다. 이 결론들은 손증명이며, 특정 두 궤도가 반드시 같은 합류 구간에 들어온다는 보장은 아직 없다.

**[여러 크기에서 유지되는 합류 분할](notes/all_bases/rivers/TowerPartitions.md)**을 얻었다. 시작 범위를 지수적으로 늘려도 첫 하위 구간을 통과한 뒤에는 진입 위치가 다시 좁아진다. 그다음 하위 구간에서 이동량이 1 커진다는 사실을 이용하면, 출구 개수의 상계를 유지하는 데 층마다 이동량 1만 쓰면 된다. 이를 반복하면 같은 대표들이 여러 번 지수적으로 커지는 경계까지도 서로 구별되는 구간이 생긴다. 높은 자리에 숫자를 붙이는 연산은 각 그룹의 이름을 바꾸는 순열로 나타난다. 첫 대표들의 위치 자체는 이미 클 수 있다. [검산 코드](notes/all_bases/rivers/verify_tower.py)는 작은 모형의 실제 궤도에서 이 항등식들을 검사한다.

**[한 이동량으로 여러 시각의 자릿수 제어](notes/all_bases/rivers/DigitSteering.md)**는 시작점 크기에 제한이 없다. $D=b-1=2^\alpha m$, $F(x)=x+s_b(x)$라 하자. $x\equiv y\bmod m$이고 $g=|F(y)-F(x)|>0$이면, 길이가 $C_b b^{\lceil(g+1+s_b(g-1))/D\rceil}$ 이상인 모든 이동량 구간에서 원하는 법 $D$ 나머지를 가지면서 두 점을 $1+\max(1,\alpha)$걸음 안에 합치는 이동량이 존재한다. 첫 자리올림으로 간격을 $D$ 미만으로 줄이고, 뒤의 자리올림들은 같은 이동량의 높은 자릿수로 제어한다. [정수 예시](notes/all_bases/rivers/verify_steering.py)와 [시간을 늘리는 별도 추정](notes/all_bases/rivers/ShiftedWindows.md)도 있다.

따라서 길이 $L$인 구간에서 지정한 법 $D$ 나머지의 모든 이동량에 대해 살아남는 두 대표는 같은 위상일 때 $g\ge D\log_b L-D\log_b\log_b L-O_b(1)$을 만족해야 한다. 이 하한은 위의 모든 층에 적용된다. 서로 다른 위상이나 더 멀리 떨어진 대표들을 배제하는 일은 남아 있다. 이동량을 고를 수 있는 결과와 원래의 고정 이동량 문제를 구별해야 한다.

**기초가 되는 [출구 함수들의 공통 구조](notes/all_bases/rivers/CommonTransversals.md)**를 먼저 읽어도 좋다. 큰 블록의 출구 함수는 작은 블록의 출구 함수 $b$개를 차례로 합성한 것이다. 이때 가능한 출구 개수를 세면, 반례가 있을 경우 여러 이동량과 블록 크기에서 이 개수가 일정한 직사각형 범위를 얻는다. 입력이 어느 출구로 가는지에 따른 분할은 이동량에만 의존하며, 출구 집합은 이동량과 블록의 지수를 합친 매개변수 $J=d+(b-1)k$에만 의존한다. $J\equiv d-1\pmod{b-1}$이면 각 출구 집합은 각 입력 그룹에서 정확히 한 점씩 가져야 한다. [유한 검산](notes/all_bases/rivers/verify_transversals.py)과 일반 증명을 구분한다.

**[여러 이동량에 공통인 한 쌍](notes/all_bases/rivers/CommonPair.md)** 역시 중요한 필요조건이다. $p=57(b-1)$, $P=b^h$, $L=\lfloor P/h^{p+4}\rfloor$로 둔다. 일반 추측이 어떤 고정 이동량에서 실패한다면 모든 충분히 큰 $h$마다 다음 조건을 만족하는 쌍이 생긴다.

- 두 시작점은 $[0,P+P/h^2]$ 안에 있다.
- $[P-P/h^2,P]$ 안에 공차 $b-1$, 길이 $\lfloor L/3\rfloor$ 이상인 이동량 수열이 있다.
- 이 수열의 **모든** 이동량에서 같은 두 시작점이 동일한 두 배 순환에 속하고 $b^{\lfloor L/4\rfloor}$걸음까지 합류하지 않는다. 걸음 수를 서로 다르게 잡아도 마찬가지다.

따라서 이 조건을 임의로 큰 척도에서 배제하면 충분하다. [이동량을 고르는 기존 정리](notes/all_bases/rivers/PowerDrift.md)는 작은 입력 구간을, [시각차 구성](notes/all_bases/rivers/PrescribedLag.md)은 선택한 올림 주변의 여러 구간을 처리한다. 이 결과들을 위 공통 쌍 전체에 적용할 방법이 아직 필요하다.

### 임의 진법의 손증명 결과

1. [희소한 시각을 세는 증명](notes/all_bases/rivers/SparseClocks.md)과 [명시적 상수](notes/all_bases/rivers/ExplicitCeilings.md)로 $H_X=1+\log(2+e+\log_b^*X)$일 때 $R_b(e;X)\ll_b H_X^p\log(2+H_X)$를 얻었다. 고정 $e$에서 $\log_b^*X$의 모든 양의 거듭제곱보다 느리게 증가하는 상계다. 전체 합류류 개수의 유한성은 열려 있다.
2. [정해진 시각차의 빠른 합류](notes/all_bases/rivers/FastMeetings.md)에서 $g,r>0$을 고정한다. $T_e^n(x)=T_e^{n+r}(x+g)$인 시작점이 존재할 필요충분조건은 $\gcd(2^r-1,m)\mid g$이다. 조건이 맞으면 $n=1$만 허용해도 시작점 수가 $X^{\beta+o(1)}$이다. $n\le N$, $N\log\log X=o(\log X)$에서도 지수는 같다. $\beta$는 $\sum_{j=0}^{b-1} b^{-\beta(1+rj/(b-1))}=1$의 해다.
3. [정수 검산](notes/all_bases/rivers/verify_sparse_clocks.py)은 올림과 시계 항등식의 표본을 확인한다. 이 절의 새 결과는 Lean 형식화 전이며 임의 진법의 완전증명은 아직 없다.

### 7진법의 형식 검증 완료

[계수 1의 첫 통과](notes/base07/LeanSevenExit.md)를 Lean으로 증명했다. $P=7^h$, $h\ge8$, $i\le x_i<7^{h-4}$에서 위상 2와 4의 첫 통과는 각각 $(P-228,P+4)$와 $(P-186,P+8)$이다. [최종 블록의 합류](notes/base07/SevenTerminal.md)에 쓰이는 42걸음 차이를 확보했다. [네 블록 전체의 합류](notes/base07/LeanSevenComplete.md)도 형식화했다.

[계수 3의 지연 정리](notes/base07/LeanSevenWindow.md)도 66단계로 증명했다. $h\ge89$, 초기 높이 $4P/343+P/7^{19}$ 이하에서 $2P/7+P/7^5$까지의 입력은 $P$에 도달하지 못한다. [큰 입력의 이른 통과와 마지막 올림](notes/base07/LeanSevenTerminal.md)도 Lean으로 검증했다. [세 블록의 전달 정리](classification/lean/Classification/Seven/Rows/Feeds.lean)는 각 출구가 다음 입력 범위에 속함을 증명한다.

### 6진법의 형식 검증 완료

**두 대표를 시각 $4P$의 같은 위상까지 추적하고 마지막 부호 점화식으로 환원했다.** $h=6^\ell+11$, $P=6^h$, $Q=P/6$이다. [두 궤도의 진행](notes/base06/LeanSixRows.md)과 [조건부 판정](classification/lean/Classification/Six/Signed/Reduction.lean)을 참조한다.

[Signed.closingLaw](classification/lean/Classification/Six/Signed/Scales.lean)로 마지막 가정까지 증명했다. [영문 증명](notes/base06/LeanSixComplete.md)은 $K=1294$에서 위상 1의 허용 입력이 모두 1349로 가는 기초 사례와 큰 척도로의 귀납을 설명한다. [최종 정리](classification/lean/Classification/Six/Complete.lean)에는 별도 합류 가정이 없다.

| 검증한 단계 | 핵심 결과 |
|---|---|
| [도달 하한](notes/base06/LeanSixExit.md)과 [공통 경계](notes/base06/LeanSixReduction.md) | 유계 시작 범위의 비영 위상을 한 경계에서 나머지 1과 4로 줄인다. |
| [첫 통과](notes/base06/LeanSixLaunch.md) | 두 대표를 $(Q,9)$와 $(2Q+1,11)$로 줄인다. |
| [세 시간 구간](classification/lean/Classification/Six/Windows.lean) | [I](notes/base06/LeanSixCells.md)·[II](notes/base06/LeanSixOne.md)는 $P/6+P/6^7$까지, [III](notes/base06/LeanSixGrid.md)는 $2P/9$까지 통과를 배제한다. II에는 등식이 필요하다. |
| [세 도달 하한](notes/base06/LeanSixHalf.md) | 9 쪽의 두 번째 통과는 $2Q+P/6^7<I\le7Q/2+1$에서 일어난다. |
| [마지막 행 진입](classification/lean/Classification/Six/Rows/Pair.lean) | 두 경로가 위상 3으로 들어간다. 높이의 절댓값은 $6h+1$ 이하다. |

**10진법의 전체 판정과 합류류 세 개를 Lean으로 증명했다.** $x+e>0$, $y+e>0$인 모든 자연수에서 두 궤도가 합류할 필요충분조건은 $\gcd(x+e,9)=\gcd(y+e,9)$이다. $e=0$일 때는 각 양의 정수 $x$가 $\gcd(x,9)$의 강과 만난다. [최종 정리](classification/lean/Classification/Decimal/Complete.lean), [독립 명세](classification/lean/Audit.lean), [영문 증명](notes/base10/LeanDecimalComplete.md)을 참조한다. 아래의 10진법 기록은 정렬, 상계, 기초 사례의 순서로 쌓아 온 중간 결과다.

**부호 있는 동기화의 첫 기초 사례 $D_0(9998)$을 Lean으로 증명했다.** 시각 10950의 2059개 허용 상태가 시각 6849에서 9993으로 모인다. [영문 증명](notes/base10/LeanDecimalFirstSeed.md), [Lean 정리](classification/lean/Classification/Decimal/PairCycle/Sync/Seed.lean), [독립 검산](notes/base10/verify_decimal_first_seed.py)이 있다. 다음 기초 사례와 이후 귀납을 위한 역방향 상계도 증명했다. 이 단계에서 임의로 큰 척도로 확장하는 귀납이 남아 있었다.

**10진법의 (3,6) 두 위상을 같은 시각과 위상으로 정렬했다.** [영문 증명](notes/base10/LeanDecimalPairSort.md)과 [Lean 정리](classification/lean/Classification/Decimal/PairCycle/Sort/Result.lean)가 있다. $K=9h$일 때 $U=10^{\lfloor K/18\rfloor}$에서 $|y|\le10^{\lfloor K/45\rfloor}$이고 $(-1)^U(y-U+3)\equiv3\pmod9$이다. 이 단계에서는 시각 0에서 한 점에 모이는 척도 $h$가 임의로 크게 존재한다는 조건을 사용했다. 전체 판정은 이 조건 아래 Lean을 통과했다.

**10진법의 (3,6) 순환에서 높이 상계와 첫 블록의 분리를 증명했다.** $A=10^h$에서 이동량 $A-9h+7$인 국소 궤도가 $A^2+v$를 방문하고 $v\equiv3\pmod9$이면 $v\le11h$ 또는 $v\ge A/10$이다. 충분히 큰 $h$와 시작점 $u\le A+9h+7$을 가정한다. [영문 증명](notes/base10/LeanDecimalPairUpper.md)과 [Lean 정리](classification/lean/Classification/Decimal/PairCycle/Front.lean)를 참조한다. 이 분리를 다음 두 블록에서 위상을 정렬할 때 사용한다.

**10진법의 나머지 3·6 순환에서 도달 하한을 Lean으로 증명했다.** 계수 0의 위상 6과 계수 1의 두 위상을 [한 정리](classification/lean/Classification/Decimal/PairCycle/Exit.lean)로 묶었다. [시작 조건과 증명](notes/base10/LeanDecimalPairExit.md)을 참조한다. 임의의 양의 100의 배수를 목표로 쓸 수 있다. 앞으로 필요한 것은 상계와 위상 정렬, 정렬된 경로의 합류다.

**10진법 단위원 전체의 합류를 Lean으로 증명했다.** 모든 고정 이동량 $e\ge0$에서 $3\nmid x+e$이면 $x,y$가 합류할 필요충분조건은 $3\nmid y+e$이다. 특히 보통의 10진 강에서는 1의 강과 만나는 시작점이 정확히 3의 배수가 아닌 자연수다. [영문 증명](notes/base10/LeanDecimalUnits.md), [전체 정리](classification/lean/Classification/Decimal/Units.lean), [별도 명세](classification/lean/Audit.lean)가 있다. 0번 순환은 앞에서 처리했다. 이 단계에서 (3,6) 순환의 합류만 가정으로 남았다.

**10진법 계수 5의 지연 상계를 Lean으로 증명했다.** $P=10^h$, $Q=P/10$일 때 시작 높이 $0.0061P$ 이하의 단위원 비교 경로는 시각 $0.20000001P$까지 $0.9P$에 이르지 못한다. [영문 증명](notes/base10/LeanDecimalFive.md)과 [Lean 환원](classification/lean/Classification/Decimal/Front/Dip.lean)을 참조한다. 이 단계에서 단위원 쪽을 시각 $Q$ 이상 $3Q$ 미만에 높이가 $1.061Q$ 이하인 순간을 한 번 찾는 문제로 환원했다.

**10진법에서 선택한 단위원 합류 구간의 폭을 오른쪽 끝 자릿수의 3.6배 이상으로 높였다.** 각 $e,n\ge0$에 대해 $a>n$, $w\ge n$, $9\mid a+e$로 잡아 $[a,a+w]$ 안에서 $3\nmid x+e$인 모든 시작점이 한 점을 지나게 할 수 있다. [11단계 상계](notes/base10/LeanDecimalFour.md)와 [Lean 정리](classification/lean/Classification/Decimal/Front/Wide.lean)를 참조한다. [전체 판정](classification/lean/Classification/Decimal/Front/Result.lean)의 이 단계에서 사용한 두 가정은 계수 5에서 $[3Q,3Q+P/10^8)$의 반복 배제와 (3,6) 합류다.

**10진법에서 선택한 합류 구간의 폭을 오른쪽 끝 자릿수의 9/10 이상으로 확보했다.** 임의의 고정 이동량 $e$에서 이런 구간을 임의로 멀리, 임의로 길게 잡을 수 있다. 구간 안의 모든 $3\nmid x+e$인 시작점이 한 점을 방문한다. [마지막 두 블록의 증명](notes/base10/LeanDecimalGate.md)과 [Lean 정리](classification/lean/Classification/Decimal/Gate/Wide.lean)를 참조한다. 이 단계에서는 계수 5와 4에서의 진입 범위 및 (3,6)의 합류를 가정해 전체 판정을 얻었다.

**10진법에서 임의 길이의 단위원 합류 구간을 Lean으로 증명했다.** 임의의 e와 n에 대해 $a>n$이고 $9\mid a+e$인 위치를 골라 $0\le t\le n$, $3\nmid t$인 모든 $a+t$가 한 점을 지나도록 할 수 있다. [상계 증명](notes/base10/LeanDecimalBands.md)과 [통합 정리](classification/lean/Classification/Decimal/Bands.lean)가 있다. 이 단계에서 둔 세 블록의 진입 조건 중 계수 3은 위에서 해결했다.

[10진법의 도달 하한과 복귀](notes/base10/LeanDecimalAscent.md)를 Lean으로 증명했다. [전체 판정으로의 환원](classification/lean/Classification/Decimal/Approach.lean)의 중간 단계에서는 앞 세 블록의 진입 범위와 마지막 블록에서 시각 $10^h-10000$까지의 상계가 필요했다.

**10진법 단위원의 국소 합류를 Lean으로 증명했다.** [세 차례의 빌림](notes/base10/LeanDecimalTerminal.md)으로 마지막 여섯 경로를 직접 합쳤다. 각 이동량에서 임의로 먼 곳에 연속 370개 정수의 구간을 만들고, 그 안에서 x+e가 3의 배수가 아닌 246개를 하나의 합류점으로 보낸다. [전체 분류로의 환원](classification/lean/Classification/Decimal/Blocks.lean)에는 앞선 구간의 통과 증명과 (3,6) 합류가 남아 있다.

**8진법은 모든 고정 이동량에 대해 합류류가 정확히 세 개임을 Lean으로 증명했다.** 출발점 $x,y$에 대해 $y+e$의 법 7 나머지가 $x+e$의 1배, 2배, 4배 중 하나의 나머지와 일치하면 두 강이 합류하고, 그 역도 성립한다. [통합 정리](classification/lean/Classification/OctalComplete.lean)와 [다른 방식으로 정의한 궤도에서의 검증](classification/lean/Audit.lean)을 참조한다.

### 8진법 형식화의 경로

아래 표의 중간 단계는 해당 조건을 가정한 정리다. 두 순환에서 그 조건을 모두 증명해 최종 판정에 연결했다.

| 단계 | 결과 |
|---|---|
| 공통 환원 | [네 블록](notes/all_bases/common/LeanBlocks.md)의 [부호 시계](notes/all_bases/common/LeanClock.md)를 따라간다. [늦은 반복](notes/base08/LeanGate.md)과 [두 번째 블록의 반복 배제](notes/base08/LeanQuiet.md)를 이용해 첫 두 블록 뒤의 입력 범위를 제한한다. |
| 공통 비교 | [시간 하한](notes/base08/LeanGrid.md)과 [계수 4의 속도](notes/base08/LeanFourth.md)를 이용해 두 순환 각각의 [충분조건](notes/base08/LeanSides.md)을 얻는다. |
| $(1,2,4)$ | [작은 입력](notes/base08/LeanQuartic.md)과 [큰 입력](notes/base08/LeanHigh.md)을 처리한 뒤 [반복 시각 제한](notes/base08/LeanTiming.md)과 [지연 귀납](notes/base08/LeanLag.md)으로 중간 구간을 배제했다. |
| $(3,6,5)$ | 마지막 8분의 1 구간에서 [시각 $Q$의 범위 분리](notes/base08/LeanSplit.md)를 증명했다. [계수 3의 지연 부등식](notes/base08/LeanCubic.md)은 비용 비교 38회와 계수 2로의 변환 12회를 사용한다. |
| 전체 분류 | 모든 허용된 시작점을 포괄하는 서로 다른 양의 대표 세 개가 존재한다. [공리 검사](classification/lean/axioms.txt)는 최종 정리와 중간 정리를 함께 확인한다. |

### 네 블록 안에서의 역할

8진법의 네 블록에서 공통으로 쓰는 [첫 통과와 반복 횟수](notes/all_bases/common/LeanClock.md)를 먼저 증명했다. 아래 표에는 각 단계에서 검증한 결론을 정리했다.

| 구간 | Lean으로 증명한 내용 |
|---|---|
| 마지막 블록 | [64행 검사](notes/base08/LeanAscent.md)와 [복귀 추정](notes/base08/LeanWait.md)으로 도달 하한을 얻고, [상한 환원](notes/base08/LeanUpper.md)과 [지연 부등식](notes/base08/LeanDelay.md)으로 [마지막 8192행](notes/base08/LeanWindow.md)과 [세 위상의 합류](notes/base08/LeanOctal.md)에 연결했다. |
| 끝에서 두 번째 블록 | [조기 통과](notes/base08/LeanSpeed.md), [재도달](notes/base08/LeanRestart.md), [지연](notes/base08/LeanCell.md)을 결합해 두 진입 구간에서 마지막 블록의 허용 범위까지 옮겼다. |
| 세 선행 블록 공통 | [늦은 반복](notes/base08/LeanGate.md)이 한 번 일어나면 다시 반복하지 않고 다음 블록의 진입 오차가 작거나 P 근방에 놓인다. |

다른 진법의 형식화는 [통합 프로젝트](classification/lean/HANDOFF.md)와 [진법별 조건부 환원](classification/lean/Classification/Reduction.lean)을 참조한다. 6진법의 비영 순환과 10진법의 $(3,6)$도 각각 별도의 증명으로 해결했다.

6진법의 두 대표가 반복하는 행의 수는 4회와 6회다. 이 차이 덕분에 마지막 구간에서 위상이 일치한다. 이 결론에 필요한 [세 시간 부등식](notes/base06/SixWindows.md)은 [마지막 통과 시각의 자릿수 제약](notes/all_bases/comparison/DigitDelay.md)을 이용해 공통 부등식 하나로 줄였다. [정수 연산 검사](notes/base06/verify_six_windows.py)는 $6^4=1296$개 위치와 36걸음짜리 시계를 사용한다. 손으로 이 부분을 간소화하는 과제가 남아 있다.

7진법에서 $P=7^h$이다. 손증명은 $h=7^l-l^2$을, Lean은 $h=7^l-300l$을 쓴다. 네 블록의 계수가 $4,3,2,1$ 순으로 내려간다. 첫 블록에서 시계 $P/7$의 위치를 두 범위로 나누면 [큰 입력의 이른 통과](notes/base07/SevenEarly.md)와 [작은 입력의 지연](notes/base07/SevenWindow.md)이 같은 위험 구간을 피한다. 마지막에는 42걸음 차이가 만든 간격에 맞춰 다음 올림을 선택한다. [정수 검산](notes/base07/verify_seven_window.py)은 높이 구간 97개와 시계 위치 49개를 쓴다. Lean은 더 큰 초기 범위를 다루는 66단계의 격자 비교를 쓴다.
