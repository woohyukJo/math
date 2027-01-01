# 일반 디지털 강 연구 지도

**[전 진법 영문 논문](all_bases/papers/MeetingInEveryBase/MeetingInEveryBase.pdf)** · [원본](all_bases/papers/MeetingInEveryBase/MeetingInEveryBase.tex) · [검산](all_bases/papers/MeetingInEveryBase/verify_article.py) · [Lean 인계](all_bases/lean/handoff/README.md)

첫 쪽에 명제와 합류 원리를 요약했다. 2~6절은 자릿수와 시계를 통해 실제 궤도를 유한 목록에 넣고 합치는 공통 논증이다. 7~9절은 진법별로 필요한 추정을 공급하고 10절은 합류류 개수와 밀도를 계산한다. 부록 A~C는 유한 목록 합류, 역방향 상계와 빠른 통과, 가중치와 직선의 연결을 증명한다. 부록 D에서 보조 논증의 출처와 유한 검사의 신뢰 범위를 확인할 수 있다.

**[모든 정수 진법에서 합류의 필요충분조건을 얻었다.](all_bases/notes/rivers/AllBases.md)** $m$을 $b-1$의 홀수 부분이라 하면 $x+e$와 $y+e$가 법 $m$에서 같은 두 배 순환에 속할 때, 그리고 그때에만 두 궤도가 합류한다. 시작값과 고정된 음이 아닌 정수 $e$의 크기에는 제한이 없다. 두 궤도는 서로 다른 횟수만큼 진행해도 된다. 유한 검증을 포함한 손증명 후보이며, [유한 목록을 한 점으로 합치는 정리](all_bases/lean/Classification/General/BridgeCycle.lean)는 일반 진법에서 Lean 형식화를 마쳤다. 실제 궤도가 그 목록에 도달한다는 일반 증명은 진행 중이다.

[2진법부터 256진법까지](all_bases/lean/Classification/Native/Through256.lean)는 모든 고정 이동량에서 합류 판정을 Lean으로 증명했다. 11~256의 큰 수치 검사는 `native_decide`를 사용한다. 11진법 이상의 비영 순환에는 [하나의 합류 논증](all_bases/notes/rivers/EntranceChain.md)을 쓴다. 마지막 합류 지점부터 거꾸로 읽으면, 그 지점을 피하는 경로에서는 시작 구간을 제외한 각 비교 구간에서 시계를 한 번만 반복할 수 있다. 따라서 반복 직전의 위상 묶음은 두 배 순서로 연속해서 나타난다. 반복 뒤의 묶음에서 출구를 확인하거나 반복 직전 묶음의 빠른 비교를 이용해 이 연속열을 배제한다.

**현재 증명 경로.** [11~256의 통합 판정](all_bases/notes/rivers/FiniteEntrance.md), [257~262,143](all_bases/notes/rivers/MovingRows.md)의 통합 검사, [$2^{18}$부터 $2^{22}-1$까지](all_bases/notes/rivers/BandEntrance.md)의 분모별 검사와 [$2^{22}$부터의 공통 시계](all_bases/notes/rivers/MiddleDepth.md)가 같은 합류 논증에 필요한 조건을 공급한다. 아래에는 이전 단계에서 쓰던 방법도 연구 순서대로 남긴다.

**11~256의 공통 진입 조건을 줄였다.** [마지막 두 블록](all_bases/lean/Classification/General/FinalBlock.lean)까지 연결해, 계수와 조기 도달 및 폭 조건이 있으면 실제 배치의 네 조건 중 [마지막 정지의 분류](all_bases/lean/Classification/General/HoldTest.lean)만 남는다. 11~127에서는 이 조건도 정지 뒤의 비교 점화식으로 바꾸고 [부족량의 유한 덮개](all_bases/notes/rivers/TerminalGap.md)로 폭 1인 1,094건의 끝점 가정을 제거했다.

**[Lean 중단 지점과 다음 증명](all_bases/lean/handoff/README.md).** [높이 상계](all_bases/lean/handoff/Peaks.ko.md)와 [기울기 $b$의 계수 하한](all_bases/lean/handoff/Speed.ko.md)은 모두 11~256진법 1,142행 3,896그룹에서 통과했다. 전체 높이와 속도 1,083행에는 네이티브 계산을 썼다. 마지막 45행의 속도는 [공간 블록 검사](all_bases/lean/Classification/Native/BlockData.lean)로 얻었다. [정지 이후 판정](all_bases/lean/handoff/Post.ko.md)에서 폭 3인 29건은 [기울기 1인 직선의 배제](all_bases/notes/rivers/WideDelay.md)로 줄였다. [손실 전파](all_bases/lean/Classification/Native/UnitData.lean)는 7차부터 통과했다. [그룹별 7차 초기 손실](all_bases/lean/Classification/Native/SeedData.lean)도 모두 확인했다. [조기 도달](all_bases/lean/handoff/Early.ko.md)은 부호 비교 1,663건과 별도 역상 검사 20건 모두 완료됐다. [두 자리 비교의 조기 도달](all_bases/lean/Classification/Native/CommonExit.lean)도 128~256에서 완결됐다. 128~256진법의 [두 관측과 좁은 진입](all_bases/notes/rivers/LeanPreHold.md)을 증명했다. [실패 기록의 수와 높이 선택](all_bases/notes/rivers/LeanRecordCounts.md), [안쪽 부호 비교](all_bases/lean/Classification/General/PreExtractLaw.lean)를 연결한 [전체 판정](all_bases/notes/rivers/LeanThrough256.md)이 완성됐다. 257 이상의 비영 순환에 대한 일반적인 충분조건이 다음 단계다.

**유한 증거에서 무한 궤도까지.** [네 자리 상계 검사](all_bases/lean/Classification/General/PeakCheck.lean)가 통과하면 임의 시작 높이에 대한 선형 상계가 나온다. 네 자리의 위상 분류는 $\gcd(\ell,b^4)$로, 실제 경로의 그룹 수와 다를 수 있다. 194진법에서 대표값 1과 5인 순환은 전자가 16이고 후자가 32다. [속도 하한 검사](all_bases/lean/Classification/General/OrderedCheck.lean)도 유한 부등식에서 실제 기울기 $b$의 직선까지 연결했다.

**네 행의 장벽으로 통합.** [빠른 도달의 공통 증명](all_bases/notes/rivers/FourRowBarrier.md)은 $b\ge11,\ h\ge6$에서 $\min(b-2,\lceil b/2\rceil+8)$ 이상인 계수에 적용된다. 큰 올림에서 장벽이 깨져도 올림 시각에서 세 번 더 진행하면 회복된다. 작은 올림은 마지막 행과 그 직전 행을 모두 비교한다. [Lean 증명](all_bases/lean/Classification/General/BarrierSpeed.lean)에는 진법별 검사가 없다.

**늦은 반복의 상계도 낮은 계수 한 개에서 나온다.** [두 시간 구간만 쓰는 증명](all_bases/notes/rivers/DelayedWord.md)은 늦은 진입 높이가 $F$일 때 $U(F+1)^2$만큼 지연되면 계수 $d$의 모든 경로에서 높이가 $L(F+1)$ 이하임을 보인다. 낮은 계수의 상계를 첫 구간과 이어지는 구간에 한 번씩 쓴 뒤, 두 번째 구간의 마지막 자릿수로 비음수 경로의 지속을 배제한다. [블록에 적용한 결과](all_bases/lean/Classification/General/LastMark.lean)는 $h^3$의 여유로 충분하다. 이 단계에 필요한 선형 상계는 마지막 칸의 투영에서도 쓴다.

**큰 기울기의 처리.** [속도 $B=b^v$에 대한 상계](all_bases/notes/comparison/FastLines.md)는 $v\ge2$, $b\ge11$이면 그 직선의 계수가 $B/2$보다 커야 한다는 정리다. [Lean 증명](all_bases/lean/Classification/General/HighLine.lean)에서는 가중치를 $(B-1)/B$로 바꿨다. 좋은 위치의 가중치가 전체의 $7/8$을 넘고 작은 계수에서 지불할 수 있는 합은 $874/1000$ 이하가 된다. 양 끝의 오차를 각각 $1/4000$까지 허용해도 모순이다.

**가중치 증가량을 실제 직선으로 환원했다.** [Lean 정리](all_bases/lean/Classification/General/BernoulliLines.lean)는 $b\ge3$과 유리수 가중치에서 진법 격자의 고정 구간을 다룬다. 실제 첫 도달 기록의 가중치 증가율이 양의 유리수 문턱을 무한히 자주 넘으면 같은 위상 조건에서 문턱 이상의 값을 주는 직선이 실현된다. [실현의 의미](all_bases/lean/Classification/General/LinePortion.lean)는 임의의 정밀도와 임의의 최소 차수를 주어도 그만큼 직선에 가까운 유한한 실제 경로가 존재한다는 것이다. 이제 시간 검사에는 가능한 직선의 계수 상하계가 필요하다.

**미분을 쓰지 않는 증가량 상계.** [가중치 부등식](all_bases/notes/comparison/BernoulliLines.md)의 상한에 가까운 한 구간에서 임의의 부분구간에 대해 생기는 손실은 전체 손실보다 클 수 없다. 이 성질로 확대하면 가중치 좌표의 직선을 얻는다. 여기에서 계수가 최소인 유한 자릿수 지점 $y$를 잡는다. $y+b^{-n}$으로 한 자리만 더했을 때 최종 통과 시각은 자릿수 합이 1만 늘 수 있어 두 시각의 차이는 $b^{-k}$이다. 양쪽 구간의 내부에서 같은 비율만큼 움직이면 누적 가중치의 비율도 같아 원래 좌표에서 기울기 $b^{k-n}$인 직선이 된다. [격자에서의 구간 추출](all_bases/lean/Classification/General/CoarseExtremal.lean)과 [두 지점 논증](all_bases/lean/Classification/General/Rigidity.lean)을 Lean에서 확인했다. 연속 극한으로의 전달은 손증명 단계다.

[가중치 비율 상한](all_bases/lean/Classification/General/Concentration.lean)도 실제 첫 도달 기록에서 얻었다. 시간 구간 하나의 상을 진법에 맞춘 위치 구간들로 나눈다. 자릿수 합 차이와 상대 깊이를 함께 세어 등급 $g$에서 구간은 최대 $C_0 b^g$개, 각각의 질량 비율은 최대 $C_1(2b)^{-g}$임을 증명했다. 곱하면 공비 $1/2$의 기하급수 상계가 된다. [선택한 부분수열](all_bases/lean/Classification/General/Focused.lean)에서는 실제 한 걸음의 크기가 안쪽 위치 구간의 폭에 비해 무시할 만큼 작다.

**마감 시각의 역산.** [양의 선행 시간](all_bases/notes/comparison/ThirdPassage.md#4-the-lead)을 위해 쓰던 소진법별 검사를 없앴다. $r=\lfloor b/6\rfloor+2$단계를 거꾸로 읽으면 임의의 $b\ge2$에 대해 $a\le\lceil b/3\rceil$에서 마감 시각의 첫 도달은 $a=1$과 초과량 0을 강제한다. 초기값에 $b$를 더해도 목표보다 작아야 한다. 이 예외는 영 위상이다. [Lean 증명](all_bases/lean/Classification/General/InverseHit.lean)도 같은 부등식을 쓴다. 마감 전 도달을 보장하는 별도 하계는 여전히 필요하다.

[한 자리씩 줄이는 정리](all_bases/lean/Classification/General/MatchedCells.lean)에서는 경로가 마지막 칸을 벗어나는 시각과 높이를 추적한다. 앞자리에서 생긴 계수를 조정해, 낮은 계수 하나에서의 선형 상계로 그 아래 모든 계수를 처리했다. [유한 목록으로의 진입](all_bases/lean/Classification/General/EarlyTiming.lean)은 각 묶음에서 이 선형 상계, 필요한 가중치에 대한 증가량 상계와 실제 마지막 블록의 반복 조건으로 환원된다.

[남은 후보에 대한 시간 검사](all_bases/lean/Classification/General/SiteTiming.lean)를 초기 구간 밖에도 연결했다. 같은 표 안의 유한한 조건들에 공통으로 충분히 큰 높이를 고른다. [실제 마지막 반복에 대한 결론](all_bases/lean/Classification/General/SiteMarks.lean)은 해당 반복보다 먼저 일어난 반복과 음수 깊이로부터의 재출발을 배제한다. 마지막 반복이 이 검사 범위 안에 든다는 증명은 별도다.

**실제 궤도와 시계의 연결.** 블록 $j$의 첫 진입 오차 $u$는 $u+j+2+C\le P+H$를 만족한다. [역방향 비교](all_bases/lean/Classification/General/ReversePivot.lean)로 [음수 깊이의 크기](all_bases/lean/Classification/General/ReverseChart.lean)를 마지막 출력까지 $H+h/k$ 이하로 잡았다. 양의 정수 $k$를 먼저 정한 뒤 충분히 큰 $h$를 택한다. [시계의 반복](all_bases/lean/Classification/General/ChartTrace.lean)은 같은 물리적 칸에 두 번 나타난 사건 중 음수 깊이에서 돌아오는 경우를 제외한다.

**마지막 합류 정리의 형식화.** [유한 목록 합류](all_bases/lean/Classification/General/BridgeCycle.lean)는 임의로 지정한 등차수열에서 충분히 높은 배치를 고른다. 같은 순환에 속한 모든 항목이 실제 반복 $N+k_i$번 만에 한 점에 모인다. [고정된 범위로 환원](all_bases/lean/Classification/General/EarlyRectangle.lean)하면 각 경로가 $1\le\tau\le T,\ 0\le w\le W$인 위치 $Y-\tau b^h-1-w$ 중 하나를 지난다는 것만 남는다. $Y+e+A\equiv2\pmod m$이므로 도착 위치의 위상은 자동으로 맞는다. 128진법 이상에서 필요한 [좋은 높이들의 비율](all_bases/notes/rivers/FastPlacement.md)은 아직 별개다.

**여러 순환을 같은 높이에서 합치는 과정.** [동시 배치](all_bases/lean/Classification/General/JointRectangle.lean)에서 안쪽 배치에 쓸 정수 두 개의 높은 자리는 따로 정할 수 있다. 한쪽은 크기를 정하고 다른 쪽은 위치를 정한다. 합류시키는 대상은 각 순환 안에서만 고른다. [두 구간을 잇는 정리](all_bases/lean/Classification/General/FastPlacement.lean)는 바깥에서 $\tau$번 진행한 만큼 안쪽 출발 행도 앞서가는 것을 이용해, 합류까지 걸리는 시간의 차이에서 $\tau$를 없앤다. 안쪽에서 정해진 기한 안에 빠져나온다는 가정인 `FastExit`는 남아 있다.

[사용 가능한 높이의 개수](all_bases/lean/Classification/General/HeightRows.lean)는 $B=\lfloor S/K\rfloor$, $R=\lfloor B/(b-1)\rfloor$라 할 때 서로 다른 $BR$개로 잡았다. 전체 구간에는 $4KBR$개 이하가 있다. [이동된 예외 집합을 동시에 피하는 정리](all_bases/lean/Classification/General/SelectedEntrance.lean)는 이런 높이 중 하나를 두 경로에 공통으로 고른다. [블록 사이의 그룹 순서](all_bases/lean/Classification/General/HoldGroups.lean)도 부호 있는 시계의 반복 횟수로부터 증명했다. 예외 집합의 밀도와 조건부 시간 추정의 실제 적용은 증명해야 한다.

**첫 Lean 형식화.** [전 진법 검사 목록](all_bases/lean/GeneralCheck.lean)을 기존 1,500건 공리 검사와 분리했다. [배수의 자릿수 합 지정](all_bases/lean/Classification/General/Interpolation.lean), [높이의 합동 조건](all_bases/lean/Classification/General/HeightChoice.lean), [공통 행에서의 합류와 이를 실현하는 실제 반복](all_bases/lean/Classification/General/Increasing.lean)이 Lean 4.19에서 통과했다. 배수 $j$를 처리할 때 $j$보다 앞선 항의 차는 0이고 $j$번째 차는 $b-1$인 두 정수만 만들면 된다. 뒤의 항은 다음 단계에서 조정한다.

[11–256의 표](all_bases/lean/Classification/General/ObstructionData.lean)에서는 1,142개 순환의 대표와 주기, 비영 안정 나머지의 포괄성, 3,896개 위상 묶음과 첫 빈 열을 커널로 확인했다. [역방향 귀납 정리](all_bases/lean/Classification/General/Obstruction.lean)는 실제 반복에서 가능한 후보를 뽑고 다음 구간에 전달할 수 있다는 두 가정을 쓴다. 표를 만드는 수학적 상계와 실제 반복에서 두 가정이 성립한다는 증명은 이 결과에 포함되지 않는다. 이 단계에 포함한 정리에는 `native_decide`가 필요하지 않았다.

[시간 부등식](all_bases/lean/Classification/General/MassData.lean)과 [표 안에서의 쓰임](all_bases/lean/Classification/General/RequestsData.lean)도 커널로 확인했다. [순환별 공통 하한](all_bases/notes/rivers/LeanPreHold.md)을 사용한 Lean 표에서는 13,059건 중 블록 3 이후에 필요한 것이 1,726건이다. 각 항목에서 부호 있는 매개변수를 계산하고, 해당하는 부등식을 확인한 뒤 높이와 시간의 자릿수 가중치를 비교한다. 해당 상계의 적용까지 11~256의 합류 판정에 연결했다.

[직선에 대한 정수 부등식](all_bases/lean/Classification/General/LinePrice.lean)과 [오차를 포함한 결론](all_bases/lean/Classification/General/LimitPrice.lean)도 증명했다. 각 구간에서 사용할 직선은 다를 수 있다. 초기 위치와 증가량에서 생기는 오차가 정규화한 가중치 기준으로 각각 $10^{-14}$ 이하가 되면 충분하다. 이는 임계값에 정확히 걸리는 구간이 없다는 정수 검증 결과다.

**11–256을 같은 판정으로 묶었다.** [유한 진입 정리](all_bases/notes/rivers/FiniteEntrance.md)는 1,142개 비영 순환의 3,896개 위상 묶음에서 같은 방법으로 마지막 반복을 거꾸로 읽는다. 블록 $j$의 묶음 $i$에 남은 값을 $B_j(i)$라 하면 다음에 붙일 수 있는 값은
$$
 B_{j+1}(i)=\{a\in S(i):\ \exists a'\in B_j(i+1),\ a\le a'+1\}
$$
이다. 반복 뒤의 묶음에서 진입을 보일 때는 남거나 지워지는 표시 하나만 쓴다. 반복 전의 묶음을 쓸 때는 실제로 가능한 빠른 계수 후보들을 넣는다. 모든 집합이 비는 첫 블록은 늦어도 10이다. 128–256에서는 연속한 후보 사이의 부등식만으로도 판정되어, 원을 한 바퀴 돈 뒤의 별도 논증이 필요하지 않다.

[통합 검사](all_bases/notes/rivers/verify_finite_entrance.py)에서는 시간 상계 13,017건이 서로 다른 정수 매개변수 조합 4,398개로 줄어든다. 이 중 4,389개는 가중치 하나로 충분하다. 나머지 아홉 조합에서는 먼저 촘촘한 격자를 따라간 뒤, 마지막 허용 높이부터 거꾸로 가장 멀리 갈 수 있는 지점을 선택했다. 탐색에 성공한 격자의 24,523개 구간 중 470개만 있으면 부등식을 직접 확인할 수 있다. 원래의 점화식과 빠른 계수 상하계를 얻는 보조정리는 각각 필요하다.

**유한 목록에서 직접 합류시키기.** [새 종결 논증](all_bases/notes/rivers/FiniteBridge.md)은 마지막 구간에서 경계를 먼저 넘은 위치들만 다룬다. 원래 증명의 넓은 구간 전체를 동기화하는 정리 대신, 같은 두 배 순환에 있는 위치마다 몇 걸음을 더 진행할지 정하고 그만큼 행 번호를 조정한다. 같은 행에 모였을 때 두 위치의 차이 $\Delta$는 $b-1$의 배수다. $\lambda=(\Delta+1+s_b(\Delta-1))/(b-1)$로 잡으면 끝에 0이 정확히 $\lambda$개인 수 $U$에서
$$
  (U-1)+s_b(U-1)=(U+\Delta-1)+s_b(U+\Delta-1).
$$
같은 행에서 이 받아올림을 차례로 일으키면 이미 합쳐진 궤도는 그대로 두고 남은 서로 다른 값의 수를 줄일 수 있다. 합류까지의 추가 걸음 수는 목록 크기, 가장 큰 선행 시간, 진법과 순환 정보로 미리 정한다. 초과량은 자릿수를 배치할 정수의 크기에는 영향을 주지만 걸음 수에는 들어가지 않는다.

자릿수 합을 지정할 때는 $i$에서 $b$의 인자를 반복해서 제거한 수를 $i^\circ$라 쓴다. 두 곱의 끝에 붙는 0의 개수를 빼서 $j\mid i^\circ$일 때만 정확히 $b-1$만큼 바뀌는 자릿수 합을 만들었다. 대각선이 1인 삼각행렬을 순서대로 풀면 필요한 값을 전부 지정할 수 있다. 이 논증은 임의의 유한 목록에 대해 성립한다. [예제 코드](all_bases/notes/rivers/verify_finite_bridge.py)는 증명에서 쓰는 등식들을 작은 수로 확인한다.

**선행 시간이 커져도 걸음 수 차이가 작아지는 이유.** [빠른 비교 구간 하나](all_bases/notes/rivers/FastPlacement.md)를 마지막 합류 앞에 붙이면 높이를 고르는 조건이 단순해진다. 마지막 위치가 $Y-\tau P-1-w$인 점이 $\tau$걸음을 쓰면, 경계 너머의 작은 구간에서 출발 행이 $i+\tau-1$이 된다. 그다음 같은 목록에 도달하기까지 필요한 걸음 수는 정확히 $\tau$만큼 줄어든다. 남는 차이는 작은 구간의 유한한 목록으로 정해진다.

11 이상의 고정 진법에서 $P=b^r$라 하고 $Dr$을 $b^h$의 주어진 두 양의 배수 사이에 둔다. $0<\delta<1/2$를 고정하면 충분히 큰 모든 $h$에서 길이가 $h^{2-2\delta}$의 상수 배 이상인 정수 구간을 골라 그 안의 양의 비율만큼의 $r$을 쓸 수 있다. 이때 $\tau$와 $w$의 허용 범위가 함께 커지고, 같은 경계에서 0이 아닌 각 라벨을 따로 합친다. [높이 선택 증명](all_bases/notes/rivers/VariableHeights.md)에서는 $\delta=1/3$으로 충분하다. 이 결과는 목록에 도달한 뒤의 합류를 보장한다. 처음 두 강을 목록까지 데려오는 일은 여전히 진입 논증이 맡는다.

**0 사이 간격으로 연속 실패를 배제한다.** [간격 증명](all_bases/notes/rivers/CircularReturns.md#6-the-preceding-spacing-shortens-the-next-string)에서 $R=\lceil\log_2(b-1)\rceil$, $K=\lfloor R/2\rfloor-1$로 놓는다. $b-1>60R^2$이면 연속 실패를 막는 데 $KR-K(K+1)/2+11R$개면 충분하다. 회전 묶음 수가 이보다 작으면 원 전체에서 마지막과 처음 사이의 조건도 쓴다. $R=23$에서는 1,300개가 428개로 줄었다.

연속한 0의 마지막 위치에서 대표를 $x$라 하고 $z=b-1-2x$를 본다. 예외적으로 작은 대표로 시작하는 구간을 떼어내면, 다음 0까지의 간격이 $d$일 때 $2^d z=b-1+z'$이다. 간격이 감소하면 인접한 두 값의 차가 그 절댓값보다 큰 2의 거듭제곱으로 나누어져야 한다. 간격 $c$ 뒤에 $d$가 $n$회 반복될 때는 첫 차가 $2^c$로 나누어지고 이후 매번 $2^d$배가 되므로 $nd\le R-c$이다. 이 부등식을 서로 다른 간격에 대해 합한다.

**첫 정수에 닿는 시간과 위상 평균.** [적분을 이용한 첫 도달 시간](all_bases/notes/comparison/ReturnGrowth.md)에서는 높이 $Y$ 대신 목표에 닿기 전의 역속도를 적분한다. 장 $f$의 입력이 1만큼 커질 때 값이 적어도 $\delta$만큼 감소한다고 하자. 첫 임계값보다 비용을 $r>0$만큼 내리면 $(1+\delta)^{n-1}>1+1/r$인 $n$주기 안에 다음 정수에 도달한다. 한 주기 동안 목표를 지나지 못하면 길이가 같은 두 적분의 비가 적어도 $1+\delta$가 되기 때문이다. 위상 평균을 그대로 쓰면 $\delta=1$이므로 매번 두 배 이상이다. 이 결과로 $2^{21}\le b<2^{22}$에서 네 자리 비교의 마지막 비용 여유를 $1989/2^{21}$에서 $1357/b$로 줄였다.

[부호를 바꾼 위상](all_bases/notes/comparison/ReflectionEnergy.md)을 함께 쓰면 평균 오차 $d=\sup_x|\mathbb E\{x+\alpha\}-1/2|$가 $8d^3\le m/\ell^2$을 만족한다. 여기서 $m$은 위상의 기약분모이고 $\ell$은 주기다. 위상 집합이 반사에 닫혀 있으면 양의 편차와 음의 편차가 제곱적분에 똑같이 기여한다. 그렇지 않으면 서로 반대인 두 단위 주파수가 다른 순환에 속하므로 제곱적분의 상계가 절반이 된다. 어느 쪽인지를 실제로 판정할 필요가 없다.

**공통 시계의 시작점.** [$2^{22}\le b<2^{27}$](all_bases/notes/rivers/MiddleDepth.md)에서는 모든 비영 순환에 시계 $b^4$와 목표 높이 $b^5$를 쓴다. 이 구간에서 아래 큰 진법의 깊이 공식도 $J=4$를 준다. 따라서 $2^{22}$부터는 주기나 진법 구간에 따라 깊이 공식을 바꾸지 않는다.

$2^{21}\le b<2^{27}$에서 주기가 $\ell\le b/48$이면 개별 분모나 위상을 열거하지 않는다. $2^{22}$부터는 $\ell\le b/40$까지 같은 계산을 쓴다. $P=b/\ell$로 두고 $40\le P\le256$에서는 두 궤도의 위상을 맞춘다. [첫 귀환의 추정](all_bases/notes/comparison/ReturnMoments.md)에서 정수 하나를 내려가지 못한 주기에는 초과량 $u$가 다음 주기에 적어도 $u+\int_{p_1}^{p_1+u}(1-f_0)^{-1}$까지 커진다. 이 관계 덕분에 전 구간에 같은 속도 차이 $1/4$를 쓸 수 있다.

$P\ge256$에서는 $B=2^{21}$, $\beta=\sqrt{b/B}$, $Z=P/\beta$를 쓴다. [반사에 의한 상계](all_bases/notes/comparison/ReflectionEnergy.md)는 $d\le (Z^2/B)^{1/3}/2$이므로 $b$가 달라도 $Z$로 같은 오차를 쓸 수 있다. $Z\ge864$에서 이 상계와 22~27자리 이진 단어의 0 개수를 결합해 $g_*/b+q_1-1>.021+56.58/Z-40/b$를 얻는다. 여기서 $g_*$는 속도 $b$가 처음 가능한 계수의 최솟값이고 $q_1$은 첫 회전의 정지 구간 오른쪽 끝이다.

[마지막 속도 부등식](all_bases/notes/rivers/verify_middle_depth.py)은 17곳에서 확인하면 충분하다. 위상을 맞추는 세 구간에서 각각 네 꼭짓점을 쓰고, 직접 비교에서는 다섯 곳을 쓴다. 너비가 늘 때마다 확보하는 속도 차이가 필요한 증가분보다 크므로 너비의 양쪽 끝을 모두 검사하던 단계를 줄였다. 귀환 횟수와 상수의 부등식은 별도로 검사한다.

**8,388,608진법부터는 분모를 열거할 필요가 없다.** [긴 주기 증명](all_bases/notes/comparison/LongPeriods.md)에서 $P=b/\ell$로 둔다. 두 배 순환을 더 작은 분모로 내려보낼 때 주기가 $r$분의 1로 짧아지면 시간 주파수 중 $r$의 배수만 남는다. 공간 주파수의 부호를 바꾸거나 2를 여러 번 곱해도 이 $r$은 같다. 그래서 해당 시간 주파수들의 기여를 먼저 전부 더한 다음 가능한 $r$ 가운데 최댓값을 한 번만 취한다. 필요한 약수는 119 이하이다.

두 종류의 원시함수가 오차를 줄인다. [시간 방향](all_bases/notes/comparison/TemporalPrimitive.md)에서는 움직이는 경로의 양 끝에서만 공간 위치를 고정한다. 그 위치에서 주기적 톱니함수를 차수 $n-1$의 삼각다항식으로 근사하면 적분 오차가 정확히 $1/(4n)$이다. 이를 원래의 유계 함수와 합성곱하면 두 끝의 오차를 합쳐 $7/(24nP)$ 이하로 묶을 수 있다. 나머지 시간 주파수의 꼬리는 역제곱으로 감소한다.

[공간 방향](all_bases/notes/comparison/LongPeriods.md#4-integrating-the-error-in-the-mean)에서는 평균장을 매끄럽게 만들 때 생기는 오차를 $H_0$, 그 주기적 원시함수를 $\mathcal H$라 한다. 경로의 기울기가 $u$일 때 $\mathcal H$에 $u/\max(.4^2,u^2)$를 곱하고 미분하면 $|u|\ge .4$인 구간에서 $H_0$가 상쇄된다. 남는 항은 크기가 훨씬 작은 $\mathcal H$와 기울기 변화로 제어한다.

[고정 주파수 검사](all_bases/notes/comparison/verify_long_periods.py)는 $1<P<40$을 39개 구간으로 덮는다. $b\ge2^{23}$에서는 모든 기약분모에 통한다. $2^{22}\le b<2^{23}$에서도 기약분모 $m$이 $b-1$보다 작으면 $m<b/2$가 주는 제곱근 이득 덕분에 같은 검사를 쓸 수 있다. 주파수 상계의 최소 여유는 $32\le P<33$에서 $0.029821$이고, 입구 조건의 최소 여유는 두 구간에서 각각 $0.001407$, $0.000801$보다 크다.

**느린 자릿수만 평활화하기.** [네 자릿수를 한 번에 비교하는 방법](all_bases/notes/comparison/SlowDigits.md)에서는 가장 빠른 자릿수를 그대로 둔다. 그 위 세 자릿수에서 받아올림이 일어나는 시점만 184주기에 걸쳐 나누어 반영한다. 시간과 높이를 정수 주기만큼 옮겨도 가장 빠른 자릿수의 소수 부분은 변하지 않는다. 이 덕분에 첫 속도를 따로 계산한 뒤 다음 단계로 넘길 때의 $1/\sqrt b$ 크기 오차를 $380/b$로 바꿀 수 있다. 위상 자체를 추정하는 오차는 별도로 남는다.

바뀐 경로에는 천천히 움직이는 항이 생긴다. 높이의 소수 부분을 중심이 0인 구간으로 옮긴 뒤 양 끝값이 같은 삼차다항식을 적분에 더한다. 정수 높이를 지나도 이 다항식은 뛰지 않는다. [유리수 검사](all_bases/notes/comparison/verify_slow_digits.py)에서 지수 가중 제곱평균의 제곱근은 $0.803205$ 이하였다. 따라서 기존에 쓰던 상계 $0.804$와 푸리에 추정을 그대로 적용할 수 있다.

**4,194,304진법부터는 위상 순서를 읽지 않아도 된다.** [$2^{22}\le b<2^{23}$의 검사](all_bases/notes/comparison/BandScan.md)에서 진법과 기약분모의 조합을 32,470,438개 다루던 계산을 줄였다. 이제 홀수 분모 $m=b-1$인 2,097,152개에서 주기를 구한다. 그중 $\ell>b/40$인 1,324,428개에만 개별 상계를 적용한다. 마지막 78,395개는 [주파수별 제곱합](all_bases/notes/comparison/JointBand.md)을 써서 45개의 공통 비교로 처리했다. 하나의 공간 주파수를 두 배로 바꾸어도 같은 궤도에 있으면 푸리에 계수의 절댓값은 같다. 이 성질로 모든 시작 위상에 대한 오차를 한꺼번에 묶는다.

**위상 순서가 필요한 구간.** [$2^{18}\le b<2^{22}$](all_bases/notes/rivers/BandEntrance.md)에서는 홀수 기약분모 2,097,150개 중 1,259,804개가 위상 목록 없이 통과했다. 나머지는 공통 상계가 처음 부족해지는 진법에서만 목록을 만든다. 진법이 커질수록 한 걸음에 허용되는 이동량과 양 끝의 오차가 작아지므로 같은 목록을 이후 진법에도 쓸 수 있다.

[첫 단계 검사](all_bases/notes/comparison/BandScan.md)의 위상 방문 횟수는 1,294,412,829,383회에서 541,758,404,571회를 거쳐 505,240,052,657회로 줄었다. 이번에 줄인 양은 36,518,351,914회로 직전 단계의 6.74%다. 주파수 계산과 정밀 검사는 이 수치에서 제외했다. 첫 정밀 검사 뒤 남은 1,167건은 같은 순환을 반복하면서 구간을 자르는 위치를 바꿔 모두 처리했다.

**큰 진법의 공통 증명.** [$b\ge2^{27}$](all_bases/notes/rivers/CommonDepth.md)에서는 $L=1+\log_2 b$로 두고 $24\cdot3^{J-4}\ge .75L-3$인 최소 정수 $J\ge4$를 택한다. 모든 순환에서 시계 한 바퀴는 $b^J$걸음이고 목표 높이는 $b^{J+1}$이다. 주기가 길면 가장 낮은 한 자리를 먼저 평균 내고 나머지 $J-1$자리를 비교한다. 짧으면 $J$자리를 함께 비교한다. 마지막 구간이 넓을수록 앞선 단계의 끝점이 합류에 유리한 방향으로 더 많이 움직였다는 사실이 공통 공식의 핵심이다.

진법별 계산을 없애기 위해 고정된 시간 주파수에서 공간 주파수의 푸리에 계수 제곱합을 [약수에 대한 최댓값](all_bases/notes/comparison/DivisorEnvelope.md)으로 제한한다. 각 분모의 약수 대신 모든 홀수를 허용해도 상계가 충분하다. 남는 수치 입력은 [고정된 적분 두 개](all_bases/notes/comparison/verify_divisor_envelope.py)와 [끝점 부등식](all_bases/notes/rivers/verify_common_depth.py)이다. 두 적분은 각 280개 지점에서 유리수로 상계를 구한다. 더 큰 진법과 더 높은 차수는 이 두 값에서 직접 추정한다.

**직접 평균을 쓰는 이전 증명.** [$2^{32}$ 이상](all_bases/notes/rivers/LogarithmicDepth.md)에서는 진법의 크기에 따른 추가 구분과 계수표를 없앴다. 주기가 길면 각 주파수에서 시간 평균을 뺀 뒤 누적한다. [누적값의 제곱평균 제곱근](all_bases/notes/comparison/PrimitiveAverage.md)이 $1/\sqrt{12b}$ 이하이고, 이 상계는 주기 길이와 무관하다. [삼각다항식 두 개를 서로 반대 방향으로 한 칸씩 옮기면](all_bases/notes/comparison/OneMeshAverage.md) 평균 오차에서 주파수 개수의 로그 인자가 사라진다. 짧은 주기는 한 주기 안에서 시계를 좌우로 옮겨 평균을 낸다. 두 방법으로 얻은 오차를 [같은 정수 점화식](all_bases/notes/rivers/ProfileEntrance.md)에 적용한다.

이전 증명에서는 $36\cdot3^{J-4}\ge .8(1+\log_2 b)-3$을 만족하는 최소 정수 $J\ge4$만큼의 자릿수만 남기면 된다. 이 구간에서 위상 목록을 읽거나 진법별 계산을 수행할 필요가 없다. 아래의 종전 상계들은 각 도구가 나온 과정을 보여 준다.

**양쪽 끝의 분수를 세는 방법.** [$2^{18}\le b<2^{23}$에서 $b/\ell\ge1536$인 순환](all_bases/notes/comparison/RunSpacing.md)은 진법과 주기 길이만으로 합류가 따른다. 이 중 $b\ge2^{22}$에서는 $b/\ell\ge1500$이면 충분하다. 0이 연속해서 $r$번, 이어서 1이 $s$번 나타나면 0은 끝에서 두 자리까지만 센다. 이렇게 센 0의 빈도를 $v_2$라 하자. $\min(r,k+1)+\min(s,k-1)\le k\min(r,2)$이고 버린 위치들은 0이나 1에 매우 가까운 서로 다른 분수를 준다. 기약분모 $m$에 대해 $kv_2\ge1-5m/(4\cdot2^k\ell)$이다. 이를 빠른 계수의 지수 $3/4$ 추정에 넣어, 이전에 주기만으로 넘기던 경계 6000을 1536으로 낮췄다. 이전 범위인 $b<2^{22}$에서 각 분모의 최소 대상 진법을 셌을 때 두 경계 사이에 해당하는 비영 순환은 83,995,172개다.

**주기 전체를 생략하는 조건.** $2^{22}\le b<2^{23}$의 긴 주기 계산에서 기약분모를 $m$, $b=dm+1$, 순환 길이를 $\ell$, 가역 잉여류의 순환 개수를 $t_0=\varphi(m)/\ell$이라 하자. [시간에 가중치를 준 첫 추정](all_bases/notes/comparison/DiscountedMotion.md)은 $t_0\le2$, $2b\ge(t_0+1)2^{22}$, $1000b\le1009d\varphi(m)$이면 그 분모의 모든 순환을 한꺼번에 처리한다. 경로의 오차를 앞으로 적분하되 시간이 지날수록 가중치를 $e^{-s}$로 줄인다. 보정된 경로가 만족하는 미분식 덕분에 적분의 끝점이 하나만 남고, 경로가 얼마나 빠르게 변하는지도 같은 적분으로 제어된다.

[빠른 계수](all_bases/notes/comparison/PrimitiveReward.md)는 $b\ge2^{22}$에서 위상 목록 없이 $g_*/b>\lambda-.0161$을 만족한다. 경로가 옮겨 간 거리에 비례하는 오차를 그래프의 볼록함수 항으로 상쇄하면 남는 것은 누적 오차의 도함수 제곱이다. 이 양은 한 주기의 제곱평균으로 추정할 수 있다.

**주파수별 오차를 함께 묶기.** [현재 계산](all_bases/notes/comparison/OrbitAverages.md)은 공간 주파수 $1,\ldots,119$와 그 음수를 두 배 순환에 따라 분류한다. 시간 주파수를 고정하면 그 순환들의 푸리에 계수 제곱합에 상계가 생긴다. 주파수마다 가장 불리한 순환을 따로 골라도 [푸아송 커널의 적분](all_bases/notes/comparison/PoissonEnvelope.md) 하나로 오차의 합을 제한할 수 있다. 적분값이 공통 확대에 불변이고 각도에 대해 볼록하므로 기울기의 양 끝 중 하나만 계산해도 충분하다.

[구간 검사](all_bases/notes/comparison/BlockGrid.md)에서 진법·분모 조합 1,178,924개, 비영 순환 3,974,245개가 이 상계로 처리됐다. 긴 주기 첫 단계의 위상 방문 수는 6,067,736,872,885회에서 2,328,644,744,177회로 줄었다. 원래 방문의 약 61.62%를 생략했다. 여기에 분모별 주파수 계산은 별도로 든다. 이 수치는 앞선 18.92%의 감소분을 포함한다.

**시계를 앞뒤로 옮겨 위상을 맞추기.** [새 비교](all_bases/notes/rivers/SignedClockShifts.md)는 시계 한 바퀴가 $b$걸음일 때 위상 번호의 차이를 $jb+r\bmod\ell$로 맞춘다. $j$를 양수와 음수 모두 허용하면 $r$을 작게 잡을 수 있다. 두 시계가 겹치는 동안에는 $r/b$만 각도 오차로 들어간다. 양 끝의 남는 부분은 두 기준 경로의 차이 $w$가 만족하는 미분 부등식 $w'\le\{w\}+a$로 제어한다. $w$가 한 단위 늘 때마다 적어도 $\log(1+1/a)$의 시간이 필요하다.

이전 [$2^{22}\le b<2^{23}$의 긴 주기 검사](all_bases/notes/comparison/BlockGrid.md)에서 진법·분모 조합 1,941,654개와 비영 순환 18,030,484개를 이 두 상계로 처리했다. 실제 순서를 읽는 첫 단계의 위상 방문 수는 6,067,736,872,885회에서 586,838,238,119회로 90.33% 줄었다. 정밀 검사는 1,775건에서 18건으로 줄었고 빠른 계수를 위한 별도 검사는 남지 않았다. 이 수치는 앞선 개선을 포함하며, 분모별 주파수 계산과 최대 129개 점의 간격을 구하는 비용은 별도로 든다.

**작은 진법의 계수 자동 생성.** [현재 검사기](all_bases/notes/rivers/verify_generated_cycles.py)는 11~127진법의 비영 순환 400개와 위상 묶음 1,278개를 진법에서 직접 구한다. 이전 다섯 목록은 검사를 재현할 때 비교할 수 있도록 보존한다. [구간 이동](all_bases/notes/rivers/GeneratedCycles.md)을 쓰면 시계와 위치에서 같은 양을 빼고 중간 구간 하나만 검사해 같은 길이의 다른 중간 구간에 적용할 수 있다. 합류를 위한 시간 부등식은 393개 순환에서 단일 가중치로 충분하고, 7개에서 시간을 나누어 검사한다.

**위상 하나의 손실.** [새 귀납법](all_bases/notes/rivers/SinglePhaseLoss.md)은 $b^n$에서 $b^{n+1}$로 갈 때 시작 위상 번호를 $p_{n+1}=p_n-b^n$으로 옮긴다. 이 번호는 같은 묶음 안에 남고, 유한한 위상 중 하나가 무한히 자주 나타난다. 그 위상에서 속도 1로 계속 가는 궤도는 존재할 수 없다. 이 방식으로 한 묶음의 모든 위상에서 같은 유한 손실을 보이는 부담을 덜었다. 29개 묶음에서 이 논증을 사용했다.

**[11부터 31까지의 작은 진법](all_bases/notes/rivers/FiveSteps.md)** 중 11, 13, 17, 20, 21, 23~27, 29, 31진법에서 전체 판정을 얻었다. 17진법은 0번 라벨만 있다. 이 구간의 비영 라벨 38개 중 25개에서 임계 계수를 정확히 정하고, 속도 $b$의 첫 계수가 그보다 5 이상 크다는 사실을 쓴다. Lean 검증 전인 손증명 후보다.

[연속된 위상 묶음의 판정](all_bases/notes/rivers/OrbitWindows.md)은 첫 단계에서 비영 라벨 280개를 추가했다. 큰 거듭제곱에서 가능한 시작 위상을 $b^4$걸음씩 이동해 묶는다. 충분히 짧은 연속 구간마다 임계 계수와 출구 조건이 모두 확인된 묶음이 하나씩 있으면 합류를 피하는 데 필요한 실패가 이어질 수 없다. 11~111진법의 비영 라벨 325개 중 앞의 25개와 합쳐 305개를 처리했다. 23부터 46까지는 모든 정수 진법에서 전체 판정을 얻었다. [검사기](all_bases/notes/rivers/verify_orbit_windows.py)에서 `--words`를 켜면 시계 구간과 회복 시간까지 확인한다.

**초기 도달 집합의 보존.** $b^3$의 배수에서 자리올림이 생기면 같은 나머지의 더 작은 값이 한 걸음 뒤 앞설 수 있다. 매 시각 나머지만 맞는 작은 값으로 바꿀 수 있게 허용한 상계에서는 실제로 들어갈 수 없는 경로도 커졌다. 처음 $15b^2$시각의 진입값을 개별적으로 따라가고 그 뒤의 새 진입만 공통 상계에 넣어 이 문제를 줄였다. 이 방식으로 24개 위상 묶음의 임계값 하한을 올려 비영 라벨 23개를 추가했다. 이 수는 위 280개에 포함된다.

[반복 전후의 임계값](all_bases/notes/rivers/NeighborFloors.md)을 나누어 15·16·22진법에서 라벨 하나씩을 추가했다. 특히 15진법에서는 같은 시계에서 한 걸음을 더 밟기 직전의 위상이 속도 상계를 정하고, 직후의 위상이 기다려야 하는 시간을 정한다. 이 둘을 가능한 순서대로 결합하면 세 경우의 상계가 모두 목표보다 작다. 이 단계에서 15진법과 20~46진법은 모든 라벨을 처리했고, 11~111진법의 비영 라벨 325개 중 308개를 처리했다.

[자리올림을 중심으로 한 역상 계산](all_bases/notes/rivers/CenteredCells.md)으로 14개 라벨을 추가했다. 구간 끝에서 하한을 놓치는 값들만 골라 두 방향의 자릿수 합 공식으로 한 걸음씩 거슬러 올라간다. 같은 나머지에 있어도 역상이 비어 있는 구간은 그대로 남겨 둔다. 길이 16 이상의 자리올림은 한꺼번에 다룬다. 임계값이 한 칸씩 교대하는 경우에는 마지막 구간이 끝나기 한 자릿수 전에 시계와 위치를 다시 맞춘다. 이 단계에서 2~46진법 전체를 닫았고, 11~111진법의 비영 라벨 325개 중 322개를 처리했다. 이때 남았던 라벨은 $(47,2),(51,10),(108,1)$이다.

**다섯 번째 자리까지의 귀환.** [회전 구간 논증의 연장](all_bases/notes/rivers/OrbitWindows.md)으로 남은 세 라벨까지 처리했다. $b^4$시각을 넘어서도 높은 곳에 남은 초기 궤도만 $b^5$까지 추적한다. 그 사이 새로 시작한 궤도는 시계의 상위 자릿수 합 때문에 계수가 적어도 하나 작아져 앞선 상계로 돌아간다. 이에 따라 회전 구간 목록은 283개가 됐다.

**112~127진법에서 남은 75개 라벨.** 회전 구간 판정으로 73개를 처리해 이 목록은 356개가 됐다. 115진법의 대표 2는 역상 계산으로 닫아 그 목록은 15개가 됐다. 마지막 [127진법의 대표 2](all_bases/notes/rivers/MissedCell.md)에서는 보조 계수 $-2$로 진행하는 여섯 위상이 $j b^6+b^3$ 시각에 $j b^6+68$에 도달한다. $j$는 위상에 따라 1부터 6까지 달라진다. 이 한 구간의 지연을 귀납적으로 확대하면 모든 충분히 높은 거듭제곱에서 위치가 목표의 절반을 넘지 못한다. 그 결과 속도 1을 실현하는 최소 계수는 $-1$로 정해진다. 이 계산을 끝으로 전체 진법에 대한 증명 후보가 갖춰졌다.

**공통 합류 판정.** [마지막 구간의 연결](all_bases/notes/rivers/EntranceChain.md)로 11~127진법 비영 라벨 400개의 합류 논증을 통합했다. 핵심은 한 걸음을 더 밟은 뒤의 위상에서 쓸 수 있는 계수의 여유다. 여유가 한 단위 있으면 더 넓은 출발 구간도 받아들일 수 있다. 이 규칙으로 마지막 구간의 수를 자동으로 정한다. 370개 라벨에서는 각 시간 부등식에 가중치 하나로 충분하고, 나머지 30개에서는 시간을 분할한다.

**하계의 재사용.** [회전 구간 판정의 계수 이동](all_bases/notes/rivers/OrbitWindows.md)에서는 위치에 계수 차이만큼 더하고 자릿수 합의 부등식을 적용한다. 낮은 계수의 하계를 공통 계수까지 올려 쓰고 마지막에 필요하면 한 걸음을 더 확인한다. 이로써 356개 라벨에서 하계 검사를 1,468건에서 위상 묶음 수와 같은 1,186건으로 줄였다.

**위상 순서를 이용한 통합.** [128~256진법](all_bases/notes/rivers/SuffixEntrance.md)의 742개 순환에 공통 판정을 적용했다. 이전에는 12개를 별도로 처리했다. 이제 실패가 이어질 수 있는 1,574개 순서에 한해 각자 가중치 하나로 시간 상계를 확인한다. 더 정밀한 상계가 필요한 위상 묶음 7개는 [검사기](all_bases/notes/rivers/verify_suffix_entrance.py)가 정한다.

**계수표 없는 구간.** [257~262,143진법](all_bases/notes/rivers/MovingRows.md)의 비영 순환 19,550,118개에는 짧은 주기 전용 목록을 포함해 미리 주어진 계수표가 필요 없다. 시계와 함께 격자를 움직이면 한 구간에서 다음 구간으로 갈 때 각도의 변동 한계가 줄어든다. 위상 부등식으로 부족할 때에는 정수 점화식 두 개를 비교한다. [폭을 정하는 공식](all_bases/notes/rivers/AutomaticWeight.md)은 두 직선의 양 끝과 교점만으로 가중치를 산출한다. [통합 검사기](all_bases/notes/rivers/verify_matched_rows.py)에서 `--all-periods --grid`를 사용한다. 총 5,568개 분할을 검사했다. 18,940,120개 순환은 위상 부등식으로 처리하고 609,998개만 긴 점화식을 확인했다. 이전 두 구간의 방식과 비교해 구간 사상 조회가 2,420,534,600,950회에서 391,684,908,983회로 줄었다. 격자 계산을 포함한 총 연산량과는 구분한 수치다.

[공간 블록 위의 가중치](all_bases/notes/comparison/BlockPotentials.md)를 계산할 때 시계 한 행 동안 높은 자리의 비용이 같다는 제약을 유지한다. [높은 올림에서의 회복](all_bases/notes/rivers/ShortCarry.md)에는 같은 계수에서 아래쪽 비교를 유지하다가, 실제 궤도가 더 높은 자리의 경계를 먼저 넘어서면 잠시 비교를 중지하고 그 경계에 시계가 도달한 뒤 $b$걸음 안에 다시 붙이는 방법을 쓴다. [검사기](all_bases/notes/rivers/verify_short_carry.py)는 두 방향의 가중치와 높이 부등식, 마지막 시간 조건을 함께 검사한다.

**[128부터 256까지 모든 진법의 합류 판정](all_bases/notes/rivers/FullBand.md)은 유한 검증을 포함한 손증명 후보다.** 첫 증명에서는 이 구간의 영 아닌 라벨 742개를 [첫 단계](all_bases/notes/rivers/RadixBand.md)에서 730개, [추가 논증](all_bases/notes/rivers/FullBand.md)에서 12개 처리했다. 각 라벨의 결론은 모든 허용 시작값과 고정 이동량에 적용된다. Lean에서는 공통 조기 도달까지 증명했고 합류 판정은 아직 조건부다.

**[257부터 65,535까지](all_bases/notes/rivers/MatchedRows.md)** 기존 구간의 영 아닌 두 배 순환은 2,810,092개다. 159,192개는 [짧은 주기 정리](all_bases/notes/rivers/ShortPeriodBand.md)로 처리하고, 2,650,900개는 같은 [두 유한 비교](all_bases/notes/rivers/RowBarriers.md)로 처리한다. [첫 탐색](all_bases/notes/rivers/WordEntrance.md)에서 남는 567개도 위상만으로 매개변수를 생성한다. 483개는 곧바로 통과한다. 나머지 84개는 순서를 반영한 속도 하계를 쓰고, 이 중 38개는 역방향 검사로 연속 실패 길이도 줄인다. [옛 계수표](all_bases/notes/rivers/row_prices.txt)는 비교용으로 남겨 두었다.

핵심은 역방향에서 허용하는 결손 $K b^2$과 순방향 대기 시간 $Jb$를 분리하는 데 있다. 실제 역방향 계수에는 한 단위의 여유가 있다. 마지막 $b^2$걸음은 시계의 자릿수 합을 직접 더해 상계를 얻고, 그 이전에는 시계의 상위 자릿값이 공간 이동에 드는 한 단위를 지불한다. 따라서 $K=J-1$에서 $K=J+1$까지 허용할 수 있다. 확대된 범위에서는 처음 $Jb$걸음 안에 음수 구간의 하한에 도달하는지도 확인한다. 이 방법으로 258진법과 456진법의 별도 논증을 통합했다. [통합 검사](all_bases/notes/rivers/verify_matched_rows.py)의 `--grid`는 전체 4,032개 분할을 생성하고 모든 비교를 실행한다.

[충분히 큰 모든 진법의 전체 합류 판정을 다룬 초기 손증명](all_bases/notes/rivers/AllLargeBases.md)에서는 다음 두 경로를 사용했다. 짧은 순환은 [계수 합산](all_bases/notes/rivers/CoefficientSweep.md)으로 처리한다. 긴 순환은 [두 높이의 결합](all_bases/notes/rivers/NestedHolds.md)으로 실패가 일어날 수 있는 시각을 좁히고, [빠른 비교의 역방향 전이](all_bases/notes/rivers/ReverseFastTransfer.md)로 필요한 실패를 배제한다. 모든 고정 가산량과 시작점에 동시에 적용된다. 이 초기 논증에는 명시적인 시작 진법이 없었다. 아래 후속 논증에서 충분한 하한을 제시했다. 당시 남았던 작은 진법은 이후 위의 공통 합류 판정으로 처리했다.

[어느 정도 큰 진법인가](all_bases/notes/common/BaseScales.md)에서 개별 부등식의 수치를 구분했다. 기존 설정의 한 조건은 $b=10^{1\,290\,000}$에서도 실패한다. 한 주기 증가량의 주요항을 비교하는 별도의 식은 종전에는 $\log_{10} b$가 약 5억 2795만일 때 비로소 넘어가지만, 반복 횟수의 더 강한 상계를 유지하면 280만과 300만 사이에 넘어간다. [유리수 검산](all_bases/notes/common/verify_base_scales.py)으로 확인한 각각의 비교는 전체 정리의 충분한 하한을 제시하지 않는다.

[영문 개요](README.md) · [논증별 색인](PROOF_INDEX.md) · [이전 경로와 대체 논증](legacy/README.md) · [Lean 검증 안내](all_bases/lean/HANDOFF.md)

**[$2^{16}=65\,536$ 이상](all_bases/notes/rivers/LightLaunch.md)**에서는 위상 분포와 각 위상이 나타나는 순서를 함께 추정한다. 이 결과가 무한히 큰 진법까지 담당하고, 위의 두 유한 구간이 시작 진법을 128까지 낮춘다.

[하한 $2^{16}$](all_bases/notes/rivers/LightLaunch.md)에서는 두 방향의 오차를 따로 추정한다. 느린 쪽의 비교에는 한 방향, 빠른 쪽에는 반대 방향의 오차가 들어가므로 합류 조건에는 두 오차의 합만 남는다. [위상 계산](all_bases/notes/comparison/DirectionalGrid.md)에서 남은 경우 중 96개는 첫 귀환의 적분을 정확히 계산한다.

나머지 진법과 대표의 조합 743개는 두 방향을 구분하면 1,044건이다. [위상 계산](all_bases/notes/comparison/DirectionalGrid.md)에서 위상 $\alpha_i$의 이차식 $\alpha_i(1-\alpha_i)$의 평균과 기존 오차 상계로 모든 검사 계수를 정한다. 두 배 사상의 항등식 덕분에 평균을 구할 때는 가장 가까운 정수까지의 거리만 더하면 된다. 중간 진법에서도 쓰는 [행 단위 상하계](all_bases/notes/rivers/RowBarriers.md)를 적용해 구간 함수 조회를 약 1,159억 회에서 165억 회로 줄였다. 이는 조회 횟수의 약 85.7%를 절약한 수치다. [통합 검사기](all_bases/notes/comparison/verify_shorter_scan.py)는 `--grid`에서 남은 적분 96건과 위의 정수 비교를 직접 생성한다. [기존 매개변수 표](all_bases/notes/rivers/strip_targets_16.txt)는 이전 방식과 비교할 때만 필요하다.

[이전 하한 $2^{18}$](all_bases/notes/rivers/ThreeLevels.md)에서는 세 자릿수의 소수 부분을 한꺼번에 비교한다. 큰 자리올림 직후의 부족분은 진입 높이를 처음으로 넘는 거듭제곱을 기준으로 잡아 $8b$걸음 안에 복구한다. 빠른 궤도의 속도를 추정할 때는 위반하는 경로 중 가장 짧은 것을 고르면, 임의의 점프가 있어도 누적 보상의 범위로 위상의 이동을 제한할 수 있다. 이 덕분에 [높이와 빠른 속도에 같은 위상 추정](all_bases/notes/comparison/PathBounds.md)을 쓴다.

$2^{18}\le b<2^{22}$에서는 기약분모 $m_0$마다 $m_0\mid b-1$인 가장 작은 진법 하나만 [위상 계산](all_bases/notes/comparison/OrderedGrid.md)에 넣어도 된다. 진법이 더 크면 한 걸음에서 움직이는 거리가 줄어든다. 긴 주기에서는 대칭을 반영한 대표 29,443,113개 가운데 3,080,148개에만 실제 위상 분포와의 비교가 필요했다. 이 중 3,234개는 여러 주기를 이어서 한 주기의 끝점이 다음 시작점을 제한하게 하거나, 분할의 시작점을 바꾸고 격자를 세분해 모두 처리했다. 더 짧은 주기에는 전체 평균과 이진 단어의 빈도를 썼다. [진입 부등식](all_bases/notes/rivers/verify_three_levels.py)은 주기와 진법을 구간으로 나눠 별도로 확인한다.

[이전 하한](all_bases/notes/rivers/AllPeriods22.md)의 구간 $2^{22}\le b<2^{23}$에서 $P=b/\ell$이라 두자. 당시에는 기약분모가 큰 경우 $P<56$이면 [위상을 실제 순서대로 묶었다](all_bases/notes/comparison/CyclicBlocks.md). 각 구간의 오차를 양쪽으로 계산하고, 한 주기에서 누적한 값의 최댓값과 최솟값 차이로 임의의 시작점과 관찰 시간을 한꺼번에 처리한다. 이때 구간마다 가장 불리한 위치를 독립적으로 고르면 상계가 너무 커질 수 있다. 이웃 구간 사이에 움직일 수 있는 거리만큼만 위치를 바꾸게 하자 [대칭을 반영한 대표 12,032,589개](all_bases/notes/comparison/BlockGrid.md) 가운데 정밀 검사가 필요했던 1,775개도 모두 통과했다.

$56\le P<1200$에서는 한 진법과 기약분모를 고정하고 모든 라벨의 평균 오차를 함께 제한했다. 위상에 음수를 취해도 같은 순환이면 대응하는 푸리에 계수가 실수인 점을 썼다. $P\ge1200$에서는 길이 23의 서로 다른 이진 단어에 01, 001, 0001이 몇 번 나타날 수 있는지 세면 된다. 이 세 추정을 [진입 조건 21개](all_bases/notes/rivers/verify_all_periods_22.py)에 대입했다.

주기 조건이 있는 두 결과의 적용 범위가 다르다. [주기 $\ell\le10$](all_bases/notes/rivers/ShortPeriodBand.md)은 $b\ge2048$부터다. [주기 $\ell\le b/40$ 또는 $\ell\ge b/3$](all_bases/notes/rivers/OuterPeriods.md)은 $b\ge2^{23}$부터이며 진법에 따라 허용하는 주기가 무한히 커진다.

[기약분모를 사용한 전 주기 판정](all_bases/notes/rivers/ReducedDenominators.md)은 $b\ge2^{22}$이고 $m_0=m/\gcd(m,x+e)\le b^2/2^{24}$일 때 성립한다. 따라서 $b\ge2^{23}$인 모든 홀수 진법과 $b\ge2^{22}$인 $b\equiv1\pmod4$ 진법에서는 모든 라벨을 다룬다. $2^{23}\le b<3\cdot2^{22}$에서 이 두 조건으로 남았던 경우는 짝수 진법 중 $\gcd(b-1,x+e)=1$이고 $b/40<\ell<b/3$인 라벨이다. 이 경우까지 주파수별 제곱합으로 처리했다.

[이전 하한 $2^{25}$](all_bases/notes/rivers/ThreeDigits.md)에서는 두 배 순환의 길이를 $\ell$, $P=b/\ell$이라 할 때 $P\le3.01$과 $P\ge48$ 사이를 세 자릿수 비교로 이었다.

[이전 하한 $2^{26}$](all_bases/notes/rivers/SignedEntrance.md)은 첫 출발에서 음의 높이까지 비교하고 조화수로 진입 조건을 추정한다.

[이전 하한 $2^{27}$](all_bases/notes/rivers/OneCrossing.md)은 한 칸 전진 후 남는 높이를 이용한다.

[이전 하한 $2^{28}$](all_bases/notes/rivers/ClockComparison.md)은 이 범위에서 짧은 순환에만 적용되던 주기 제한을 없앴다.

[이전 하한 $2^{30}$](all_bases/notes/rivers/LayeredComparison.md)은 첫 회전에서의 속도를 위쪽 네 자리의 비교에 직접 전달해 얻었다.

[이전 하한 $2^{34}$](all_bases/notes/rivers/ShiftedComparison.md)은 시계의 시작점을 옮겨 누적 오차를 상쇄하고 높이에 따라 출발 속도 하한을 올려 얻었다.

[이전 하한 $2^{36}$](all_bases/notes/rivers/OrbitComparison.md)은 회전 궤도마다 다른 입구 폭을 사용해 얻었다.

[이전 하한 $2^{38}$](all_bases/notes/rivers/VariationComparison.md)은 비교 구간 양 끝의 오차를 한 번씩만 계산한다.

[이전 하한 $2^{42}$](all_bases/notes/rivers/TaperedComparison.md)은 임계 구간이 좁으면 한 단계 일찍 멈추고, 넓으면 연속된 두 폭의 비율로 속도 차이를 보장한다.

[이전 하한 $2^{48}$](all_bases/notes/rivers/TransportComparison.md)은 한 자리 아래의 비용이 어떻게 변하는지 정확히 추적하고, 높이가 충분히 올라오면 더 큰 증가량을 적용한다.

[초기 짧은 순환 논증](all_bases/notes/rivers/ShortProfiles.md)은 $b\ge2^{28}$에서 $\ell\le b/2^{20}$을 추가로 요구했다. [여러 자릿수를 동시에 유지한 경로](all_bases/notes/comparison/DigitProfile.md)와 [정수 점화식의 비교](all_bases/notes/comparison/ProfileTransfer.md)를 도입한 단계다. 현재 같은 하한에서는 길이 제한을 없앴다.

[이전 하한 $2^{56}$](all_bases/notes/rivers/CentralComparison.md)은 [마지막에 필요한 비용 구간](all_bases/notes/comparison/CentralCosts.md)을 좁히고 [움직이는 경로의 위상 평균](all_bases/notes/comparison/MovingFrequency.md)을 직접 계산한다.

[이전 하한 $2^{64}$](all_bases/notes/rivers/IntegratedComparison.md)은 시각마다 [두 비교 경로의 속도 차이를 적분](all_bases/notes/comparison/IntegratedDrop.md)하고, [주파수마다 다른 반복 주기](all_bases/notes/comparison/FoldedWeights.md)를 이용한다.

[이전 하한 $2^{80}$](all_bases/notes/rivers/PeriodicBarrier.md)은 [주기 경로](all_bases/notes/comparison/PeriodBarrier.md)로 최상위 한 단계를 줄였고 [첫 자리 평균](all_bases/notes/comparison/TriangularClock.md)의 오차를 여러 주기에 걸쳐 한 번만 계산한다. 이 경로는 $128\le b\le256$의 개별 검증과 구별한다.

[이전 하한 $2^{96}$](all_bases/notes/rivers/SevenOrEight.md)은 순환 길이와 첫 단계의 임계 구간 폭에 따라 정밀도를 정한다. [속도 하한 계산](all_bases/notes/comparison/VelocityBounds.md)과 [첫 자리의 두 오차](all_bases/notes/comparison/FrequencyWeights.md)가 $2^{96}\le b<2^{128}$을 채운다.

[이전 하한 $2^{128}$](all_bases/notes/rivers/EightScales.md)은 주기가 짧을 때 한 바퀴의 평균을 직접 쓰고 길 때는 [빠른 계수와 보통 계수 사이의 간격](all_bases/notes/comparison/RelativeWidth.md)이 넓다는 사실을 쓴다.

[처음 명시한 $b\ge2^{256}$의 하한](all_bases/notes/rivers/EffectiveTail.md)은 [여덟 번 반복한 극한 연산](all_bases/notes/comparison/EightRotations.md)의 오차를 정수로 검산하고 [단계별 정수 비교](all_bases/notes/comparison/EffectiveScales.md)에 필요한 주기 수를 배분해 얻었다. [고정 진법에서의 환원](all_bases/notes/rivers/SingleCost.md)만으로 얻는 $2^{36}$은 별도의 조건부 경계다. 아래의 새 입구 폭 논증에서 같은 하한을 별도 가정 없이 다룬다.

일반 증명에 참여하려면 2절의 출구 검사와 3절의 밀도 추정을 먼저 읽으면 된다. 4절은 개별 진법에서 마지막 장애를 어떻게 넘었는지, 5절은 어떤 중간 성과를 재사용할 수 있는지 설명한다.

[큰 진법 증명의 영문 안내](all_bases/notes/common/LargeBaseReduction.md)는 현재 증명 경로와 앞선 충분조건을 구분한다. 아래의 연구 기록은 각 단계에서 남아 있던 질문도 보존했다. 개별 보조 점화식에 대한 질문이 남아 있어도 큰 진법의 합류 판정은 다른 경로로 해결할 수 있다.

[모든 큰 진법의 합류류 상계](all_bases/notes/rivers/PeriodBound.md)에 대한 손증명 후보를 얻었다. $b-1$의 홀수 부분을 $m$이라 하면 모든 이동량에서 전체 합류류는 $m$개 이하다. [조기 통과표의 동시 성립](all_bases/notes/rivers/DenseTables.md)으로 길이 $\ell$인 순환의 합류류 수를 $\ell$의 약수인 제약 최소 순위 $r_*$ 이하로 제한했다. [기울기가 다른 두 구간을 함께 쓴 상계](all_bases/notes/rivers/TwoSlopes.md)에서 $\epsilon=\exp(-(\log\log b)^{3/2})$이면 $0\le e\le k^{1-\sqrt\epsilon}$일 때 첫 출구도 전체 $m$개 이하다. 계수 구간을 합산한 새 결과는 영원히 서로 만나지 않는 궤도 수의 상계를 개선한다.

[라벨 수의 분포](all_bases/notes/rivers/LabelCounts.md)는 [아르틴 원시근 정리의 밀도 공식](https://github.com/markprizmic1-source/artin-lean/blob/2d3fe54851211576235cba6c82e85b45a2ba8dda/Solution.lean#L34-L39)으로 $X$ 이하에서 라벨이 정확히 두 개인 진법이 $2\mathfrak A X/\log X$개에 점근함을 보인다. $\mathfrak A$는 아르틴 상수다. [데데킨트 제타 함수의 영점 정리](https://math.mit.edu/~drew/erh/)를 쓰면 거의 모든 진법에서 라벨 수의 자연로그는 $(\log\log b)(\log\log\log b)$에 점근한다. 라벨 수는 실제 합류류 수의 하한이며 일반 추측이 참일 때 둘이 일치한다. [검산](all_bases/notes/rivers/verify_label_counts.py)은 순환을 직접 따라가 약수 합 공식과 대조한다.

[긴 순환을 가진 진법의 수](all_bases/notes/rivers/LongLabels.md)는 주기 조건 하나만으로 처리되지 않는 범위의 크기를 계산한다. 고정된 $c>0$에서 최대 주기가 $c b/\log b$보다 긴 $X$ 이하 진법 수는 $(X/\log X)\exp((2e^{-\gamma/2}+o(1))\log\log X/\sqrt{\log\log\log X})$로 나온다. $\gamma$는 오일러 상수다. 상계에는 고전적 소수 추정만 쓰고, 하계에는 [Kurlberg–Pomerance의 정리 6](https://msp.org/ant/2013/7-4/ant-v7-n4-p08-p.pdf#page=7)과 [데데킨트 제타 함수의 영점 정리](https://math.mit.edu/~drew/erh/)를 적용한다. 실제 반례의 수는 이로부터 하한을 얻지 못한다. [검산](all_bases/notes/rivers/verify_long_labels.py)은 소수 거듭제곱의 중복과 가중치 계산을 확인한다.

초기의 큰 진법 환원은 다음 세 결과를 중심으로 전개되었다.

- [첫 단위 속도 계수의 유한 구간](all_bases/notes/comparison/FiniteUnitBracket.md)과 [기록표 확정 절차](all_bases/notes/comparison/TerminalTables.md)는 큰 진법에서 정수 계수 후보를 세 개로 줄이고 그보다 높은 구간에서 위상별 표를 계산한다. 실제 첫 계수의 [하한](all_bases/notes/comparison/UnitTrials.md)은 두 번 이내로 올라가지만 마지막 변경은 미리 알 수 없다.
- [연속된 합류 배치](all_bases/notes/rivers/PowerPlacements.md)는 같은 조기 통과표를 합칠 수 있는 차수를 길이 $(\log H)^c$ 이상의 연속 구간으로 지정한다. 현재 경로에서는 [목표 지정](all_bases/notes/rivers/GrowingTargets.md)으로 새로운 높이 구간 안에 합류 배치를 넣는다.
- [조화수 통과 법칙](all_bases/notes/comparison/UniformHarmonic.md)은 모든 비영 순환에서 예외 궤도의 입구와 중간 위치를 제한한다. [네 위치를 쓰는 격자 추정](all_bases/notes/rivers/UniformGrid.md)은 전환 구간의 입력까지 세어 모든 충분히 큰 높이에서 출구 수를 제어한다. 현재 경로에서는 긴 순환에 대해 별도로 고른 높이에서 모든 입구의 표 도달을 보인다.

[자리올림을 앞당긴 상계](all_bases/notes/rivers/EarlyCuts.md)는 $0\le e\le k-(b+1)\log_b k-6b$인 모든 경우에 $b^{k-1}$ 미만에서 출발한 궤도들이 $b^k$에서 만드는 첫 출구를 라벨당 $\ell$개, 전체 $m$개 이하로 제한한다. [방문 위치의 상계](all_bases/notes/rivers/QuadraticWindows.md)는 고정한 $e$에서 $X$ 이하의 모든 궤도가 이 개수 안의 지점 중 하나를 $X$ 이후 거리 $O_{b,e}(X^{1-1/b}(\log X)^{1+1/b})$ 안에서 방문함을 보인다.

## 1. 합류 문제를 세 가지로 나누기

진법 $b\ge2$에서 $s_b(x)$를 자릿수 합이라 하자. 음이 아닌 정수 $e$를 고정하고 $T_e(x)=x+s_b(x)+e$를 반복한다. 시작점은 $x\ge0$, $x+e>0$을 만족해야 한다. 두 시작점이 **합류한다**는 말은 어떤 $i,j\ge0$에 대해 $T_e^i(x)=T_e^j(y)$라는 뜻이다. 두 걸음 수는 달라도 된다.

$D=b-1=2^\alpha m$에서 $m$을 홀수로 잡는다. 법 $m$에서 $x+e$의 나머지를 **위상**, 그 나머지에서 두 배씩 진행해 얻는 순환을 **라벨**이라고 부른다.

$$
T_e(x)+e\equiv2(x+e)\pmod D.
$$

따라서 다른 라벨끼리는 합류할 수 없다. 법 $m$에서 두 배 연산은 순열이므로 서로 다른 위상이 같은 걸음 수로 합류할 수도 없다. 예컨대 십진법의 3과 6은 같은 라벨의 서로 다른 위상이다. 두 위상을 합치려면 걸음 수 차이를 만들어야 한다.

| 질문 | 결론과 범위 |
|---|---|
| 모든 강이 하나가 되는가? | [임의 진법에서의 판정](all_bases/lean/Classification.lean)은 정확히 $m=1$, 즉 $b=2^\alpha+1$이다. |
| 0번 강에는 누가 들어가는가? | 모든 진법에서 $m\mid x+e$인 시작점들이 정확히 한 합류류를 이룬다. [손증명](zero_cycle/notes/AlignedZero.md)과 [Lean 정리](all_bases/lean/Classification/Basin.lean)가 있다. |
| 같은 라벨이면 항상 합류하는가? | [2~10진법 전체 정리](all_bases/lean/Classification/ThroughTen.lean)와 [별도 명세](all_bases/lean/Audit.lean)에서 증명했다. 일반적인 충분조건의 증명은 열려 있다. |

[나머지 정렬 정리](all_bases/lean/Classification/Cycles.lean)에 따라 일반 추측은 **법 $D$에서 같은 비영 나머지로 출발하는 모든 쌍의 합류**와 동치다. 같은 순환이면 먼저 양쪽에서 적당한 횟수만큼 진행해 법 $m$의 위상을 맞출 수 있다. 이어서 양쪽에 $\alpha$걸음씩 더하면 법 $D$에서도 나머지가 맞는다. 다만 더 먼 경계를 통과할 때까지 각자 소요한 걸음 수가 다르면 두 위상은 다시 달라질 수 있다.

## 2. 현재의 일반화 경로 ① 출구와 분할

이 절의 결과는 임의 진법에 대한 손증명이다. 이동량을 바꾸어 가며 검사하는 이유는 큰 수의 접두부가 고정된 동안 그 접두부의 자릿수 합이 국소 이동량에 더해지기 때문이다. 원래의 $e$는 그대로 둔다.

### 최초 출구를 세는 이유

[유한 출구 정리](all_bases/notes/rivers/ExitCertificate.md)에서 검사할 라벨 하나를 고르고, 양의 이동량 $d$와 지수 $k\ge1$에 대해

$$
Q=b^k,\qquad J(d,k)=d+Dk\le Q
$$

로 둔다. $0\le x<J(d,k)$ 중에서 $x+d$가 그 라벨에 속하는 점들을 출발시킨다. 처음 $Q$ 이상이 된 값에서 $Q$를 뺀 것이 **출구** $f_{d,k}(x)$다. 서로 다른 출구들의 집합을 $A(d,k)$, 그 개수를 **출구 수** $R(d,k)$라 부른다. 같은 출구로 가는 입력끼리 묶으면 입력의 분할이 된다.

한 출구로 모인 입력들은 이미 합류했다. 출구가 여러 개이면 그 뒤에 만날 가능성이 남아 있다. 따라서 $R(d,k)$는 전체 합류류 수 $R_b(e)$와 구별해야 한다.

**확인한 유한 범위.** $d=256$, $k=4\lceil\log_b256\rceil+4$에서 두 정수 알고리즘이 $2\le b\le64$의 입력 40,832개에서 일치했다. 조사한 210개 라벨 각각에서 출구는 하나였다. 이 계산과 [경계로 옮기는 논증](all_bases/notes/rivers/ExitCertificate.md)을 합치면 $0\le e\le255$에서 두 시작점이 모두

$$
(bM_{255-e}+1)b^{4\lceil\log_b256\rceil+4}
$$

이하일 때 판정이 성립한다. $M_j$는 [한 걸음 초과량의 극값](all_bases/notes/rivers/SparseBoundary.md)이다. 아무리 큰 유한 범위라도 시작점 상한을 없애려면 추가 논증이 필요하다.

### 공통 대표에서 거의 모든 검사로

1. [공통 쌍](all_bases/notes/rivers/CommonPair.md)은 반례가 있으면 이동량을 바꿔도 아주 오래 분리되는 **같은 두 점**이 있어야 한다는 결과다. $P=b^h$, $p=57D$, $L=\lfloor P/h^{p+4}\rfloor$라 하자. 모든 충분히 큰 $h$에서 두 점은 $[0,P+P/h^2]$ 안에 있고, $[P-P/h^2,P]$ 안의 공차 $D$, 길이 $\lfloor L/3\rfloor$ 이상의 수열에 속하는 모든 이동량에서 각각 $b^{\lfloor L/4\rfloor}$걸음까지 만나지 않는다.
2. [공통 대표 집합](all_bases/notes/rivers/CommonTransversals.md)은 한 쌍을 넘어서 입력의 분할과 출구 집합의 관계를 준다. 큰 블록의 출구 함수는 하위 블록 $b$개의 출구 함수를 합성한 것이다. 출구 수가 일정한 직사각형에서 분할은 $d$에만, 출구 집합 $A_J$는 $J=d+Dk$에만 의존한다. $J\equiv d-1\pmod D$인 조합에서 $A_J$는 각 입력 그룹을 정확히 한 점씩 대표한다. [지수 탑에서의 분할](all_bases/notes/rivers/TowerPartitions.md)은 이 구조를 여러 차례 지수적으로 커지는 경계까지 이어 간다.
3. [자연스러운 입력 범위에서의 출구 수](all_bases/notes/rivers/NaturalRanks.md)는 입력 범위를 각 검사의 $[0,J(d,k))$로 둔다. 이 경우 두 지수에서 출구 수만 같으면 기존 출구의 소멸을 새 입력이 메웠을 수도 있다. 공통으로 지나는 중간 블록을 확보하면 지정한 범위에서 이러한 교체가 불가능해진다.
4. [출구 수의 밀도 정리](all_bases/notes/rivers/RankDensity.md)는 출구 수가 유지되는 구간이 존재한다는 결과를 강화한다. 지수들을 먼저 정하더라도 대부분의 검사 위치에서 이 구조가 나타난다. 여기에는 입력의 크기가 선형인 경우와 분리되는 시간이 지수 탑 규모인 경우가 있다. 두 결론은 서로 다른 지수열을 쓴다.

세 번째 결과의 핵심은 $\psi(k)=k+\lfloor(b^k+1)/D\rfloor$로 둘 때

$$
R(d-s,n)\le R(d,k)
\quad(1\le s<d,\quad k+s\le n\le\psi^s(k))
$$

라는 전파 법칙이다. $\psi^s$는 $s$회 합성이다. 따라서 허용되는 지수에서의 최솟값 $\rho(d)=\min_k R(d,k)$는 $d$에 대해 비감소한다. 최초 최소 지수 $K_d$를 찾는 유한 종료 규칙은 아직 없다. $\rho$가 일정한 구간에서는 전파된 지수 범위 안에서 작은 입력들에 대한 분할도 유지된다. 최솟값이 결국 일정해지고 이 범위들이 계속 겹치면 그 값이 실제 합류류 수가 된다. 자세한 겹침 조건은 [NaturalRanks §4](all_bases/notes/rivers/NaturalRanks.md)에 있다.

[작은 이동량까지 한 쌍으로 검사하는 조건](all_bases/notes/rivers/SmallerDrifts.md)은 공통 쌍의 적용 범위를 넓힌다. 고정한 $e$에 반례가 있으면, 임의로 고정한 $a_*>e$에 대해 $a_*+1$부터 $P-Dh-40D$까지 공차 $D$인 **수열 전체**에서 같은 두 점이 각각 $b^{\lfloor P/D\rfloor}$회 이상 분리되어야 한다. $P=b^h$이다. 모든 진법의 충분히 큰 $h$에서 두 점은 $P$에 $h$의 다항식과 로그를 곱한 범위 안에 있다. 충분히 큰 진법에서는 하밀도가 양수인 높이들에서 $O(mP)$면 된다. [검산](all_bases/notes/rivers/verify_drift_tests.py)은 한 이동량에 관한 예외 횟수와 출구 개수 감소의 관계를 확인한다.

### 이동량마다 이웃 한 쌍만 고르는 검사

[증가하는 이웃쌍](all_bases/notes/rivers/RisingEdges.md)은 출구가 여러 개일 때 확인할 입력 쌍을 좁힌다. $F(x)=x+s_b(x)$라 하자. 간격이 $m$인 이웃에 대해

$$
F(x+m)-F(x)=2m-Dc
$$

이고, $c$는 $x$에 $m$을 더할 때 일어나는 올림 횟수다. 출구가 다르면서 이 차가 양수인 쌍을 찾으면 첫 출력의 간격은 $m$ 또는 $2m$이다. 차가 음수인 이웃쌍은 주변의 증가하는 쌍이나 그 쌍을 가로지르는 이전 입력으로 추적할 수 있다. 그래서 [명시된 크기 조건](all_bases/notes/rivers/RisingEdges.md)을 만족하는 범위에서 출구가 둘 이상이면 반드시 증가하는 증인이 있다.

[RankDensity §5](all_bases/notes/rivers/RankDensity.md)의 검사를 한 라벨에 적용하는 절차는 다음과 같다. $X=2^v$, $p=57D$, $L=\lfloor X/(1+\log X)^{p+2}\rfloor$로 둔다.

1. $X\le d<2X$마다 $j=\lfloor(2X-d)/2\rfloor$, $k=8bX+6j$, $k'=k+6L$을 선택한다.
2. $f_{d,k}$의 정의역에서 $F(x+m)>F(x)$이고 두 출구가 다른 **최소의** $x$를 찾는다.
3. 그런 쌍이 없거나 선택한 두 출구가 지수 $k'$에서 같으면 성공으로 센다.

**열린 조건은 성공 비율의 상극한이 양수인지다.** 이 조건이 성립하면 그 라벨에 대해 모든 양의 $d$에서 $\rho(d)=1$이다. 라벨마다 이 조건을 증명하면 해당 진법의 모든 고정 이동량에서 추측이 성립한다.

출구 수의 최솟값이 1보다 큰 라벨이 있다면 성공할 수 있는 검사 위치는 드물다. $B(X)=(1+\log X)^p\log(2+\log X)$라 하면, 어떤 $d_*$에서 $\rho(d_*)>1$일 경우 위 검사에서 성공하는 이동량은 $O_b(LB(X))=o(X)$개에 그친다. 지수의 증가폭을 더 크게 선택하는 경우에는 지수 탑을 여러 층 올리는 동안에도 분리되어야 하는 대표들을 얻는다. 이것만으로 영원한 분리를 결론 내릴 수는 없다.

[자릿수 조절 정리](all_bases/notes/rivers/DigitSteering.md)는 같은 위상의 **고정된** 두 점에 적절한 이동량을 준다. 첫 출력 간격 $g$가 양수이면 길이 $C_b b^{\lceil(g+1+s_b(g-1))/D\rceil}$ 이상인 모든 이동량 구간에서, 법 $D$의 나머지를 지정한 채 $1+\max(1,\alpha)$걸음 이내에 합칠 수 있다. 따라서 길이 $L$의 이동량 구간에 걸쳐 살아남는 공통 대표들은 같은 위상에서 $g\ge D\log_b L-D\log_b\log_b L-O_b(1)$만큼 떨어져야 한다. 반면 위 검사에서 고르는 이웃쌍은 $d$마다 바뀔 수 있다. 이 양화 순서의 차이가 현재 장애다.

### 이동량에 따라 달라지는 이웃쌍의 위치

위 검사의 증인으로 쓸 수 있는 쌍은 $x,x+m$ 중에서 첫 출력의 순서가 유지되고 두 출구가 다른 쌍이다. 반례가 있다면 거의 모든 큰 이동량에서 이런 쌍이 필요하다. 그렇다면 $x$를 이동량의 간단한 함수로 고를 수 있을까?

**직선과 그 주변.** [이동 이웃쌍 정리](all_bases/notes/rivers/AffineWindows.md)에서 $x=x_0+cu$, $d=d_0+ru$로 두고 정수 $u$를 길이 $L$의 구간에서 움직인다. $r>0$이고 $c$는 음수여도 된다. 고정된 기울기에서 증가하는 이웃쌍이 짧은 시간 뒤에도 합류하지 않는 매개변수의 비율은 $O_b((1+|c|+r)^2\log(2n)/\sqrt n)$ 이하이다. 여기서 $n$은 $(\log\log L)^{1/8}$ 규모다. 절편에는 크기 제한이 없다. 이 결과는 어느 유리수 기울기의 직선에서 출발해 처음 여러 걸음을 진행한 위치들의 주변까지 확장된다. [자리올림 위치의 분리](all_bases/notes/rivers/AffineCarries.md)와 [낮은 자릿수의 분포](all_bases/notes/rivers/AffineMixing.md)가 핵심이다.

**자릿수 합을 사용하는 규칙.** [계산 규칙의 정량적 상계](all_bases/notes/rivers/DigitRules.md)는 덧셈·뺄셈·자릿수 합을 중첩한 경우를 다룬다. 계산 길이를 늘리는 결론에는 중간 효과가 상쇄되지 않는다는 조건이 있다. [고정 길이에 대한 증명](all_bases/notes/rivers/DigitSpace.md)에서는 상쇄가 생길 때 독립적으로 바꿀 수 있는 변수를 추가해 그 조건을 없앴다. 이때는 예외 비율이 0으로 수렴한다는 결론만 쓴다.

구체적으로 $[X,2X)$를 연속 구간들로 나누고 각 구간에 임의의 정수 상수들을 정해 두자. 상수 개수와 허용 연산 횟수는 $X$와 무관하게 고정한다. 연산은 위의 세 가지이며, 이동량마다 다른 식을 골라도 된다. 이런 방식으로 증인이 필요한 이동량 중 양의 비율을 처리하려면, 반례가 있는 경우 구간 수가 적어도 $X$에 비례해야 한다. 반대로 구간 $o(X)$개로 그 비율을 처리할 수 있음을 보이면 해당 라벨에 대한 반례를 배제한다. **실제 출구 검사에서 그처럼 짧은 규칙으로 증인을 고를 수 있는지는 미해결이다.** 이는 가능한 모든 알고리즘에 대한 하한이 아니다.

### 실수 기울기와 유한 상태로의 확장

**직선의 분모 제한을 없애기.** [자리올림과 불변분포](all_bases/notes/rivers/CarryAction.md)에서는 이동량과 출발점을 함께 바꿀 때 각 시각의 자릿수가 변하는 법칙을 쓴다. 높은 자리 하나를 바꿔 이후 시각들에 공통으로 $b-1$만큼의 이동을 만들 수 있다. 이 이동은 모든 $b$의 거듭제곱을 법으로 한 순환 전체를 돈다. 이로부터 [실수 기울기 정리](all_bases/notes/rivers/RealLines.md)는 기울기의 절댓값과 허용 오차만 고정하면 모든 직선에 대해 균일하게 증인의 비율이 0으로 간다는 결론을 얻는다. 기울기가 천천히 변하는 곡선과 그 반올림에도 적용된다. 앞의 유리수 정리와 달리 이 결론은 수렴 속도를 주지 않는다.

**위치 변화량이 알려 주는 정보.** 반례를 가정하고 이동량마다 증인의 위치를 택하자. 인접한 이동량 사이의 위치 변화가 확률적으로 유계라면 [변화량에 대한 필요조건](all_bases/notes/rivers/WitnessIncrements.md)이 적용된다. 예컨대 평균 절대 변화량이 유계이면 충분하다. 극한분포를 하나 고르면, 임의의 작은 $\epsilon>0$에 대해 유한 구간의 변화량만으로 위치의 나머지 후보를 법 $b^h$의 전체 나머지 중 $\epsilon$ 비율 이하로 좁히면서 적중률을 $1-\epsilon$ 이상으로 만들 수 있다. 구간 길이와 $h$는 극한분포와 $\epsilon$에 따라 다르다.

**유한 상태로 증인 선택하기.** [유한 상태 선택 정리](all_bases/notes/rivers/FiniteSelectors.md)는 이동량과 후보 위치의 자릿수를 같은 자리부터 짝지어 읽는 유한 오토마타를 다룬다. 입력 하나당 허용 경로 수에 고정된 상한이 있으면, 실제로 오래 분리되는 증가 이웃쌍을 골라내는 입력의 비율이 0으로 간다. [위아래 두 자릿수 묶음의 교체](all_bases/notes/rivers/BlockVariation.md)가 핵심이다. 따라서 무한히 많은 척도에서 증인 여부를 일정한 수의 상태로 정확히 판정할 수 있다면 해당 라벨에서 반례가 배제된다. 지금의 출구 계산은 척도에 따라 표가 커진다. 이 결과로 결정불가능성을 주장할 수는 없다.

## 3. 현재의 일반화 경로 ② 고정 이동량의 밀도

이번에는 $b,e$를 고정한다. $0\le x<x+m<b^h$인 허용 이웃쌍 중 서로 다른 횟수로 진행해도 영원히 합류하지 않는 쌍의 수를 $b^h$로 나눈 값을 $p_h$라 하자.

- [이웃쌍 추정](all_bases/notes/rivers/NeighborThreshold.md)을 강화한 [복귀 구간 논증](all_bases/notes/rivers/ReturnWindows.md)은 한 위상으로 되돌아올 때의 합류류 변화를 센다. 한 라벨 $\mathcal R$의 합류류 수를 $q_{\mathcal R}$라 하면
  $$
  \liminf_{h\to\infty} h p_h
  \ge \frac{2}{D}\sum_{\mathcal R:\,q_{\mathcal R}\ge2}q_{\mathcal R}.
  $$
  그래서 $\liminf h p_h<4/D$면 충분하다. 길이 $\ell$인 각 순환에서 위상 하나만 고르고 분모를 여전히 $b^h$로 두면 해당 문턱은 $4/(D\ell)$이다.
- [RisingEdges §1](all_bases/notes/rivers/RisingEdges.md)에 따라 증가하는 이웃쌍만 셀 수도 있다. 한 라벨에서 서로 다른 합류류를 잇는 증가 이웃쌍의 수를 $V_+(b^h)$라 하면 $\liminf hV_+(b^h)/b^h<4/(3D)$로 그 라벨의 합류를 얻는다.
- [고정 간격의 밀도 1 결과](all_bases/notes/rivers/LocalMeeting.md)와 [임의 구간의 균일 추정](all_bases/notes/rivers/UniformWindows.md)은 같은 시각의 합류를 다룬다. 길이가 $L$인 임의의 구간에서 고정 간격 $g$가 $m$의 배수이면 같은 시각의 합류에 실패하는 비율은 $O_b((1+g)(\log\log L)^{-1/14})$ 이하이다. 따라서 $p_h\ll_b(\log h)^{-1/14}$이다. 위 문턱을 넘으려면 $1/h$ 규모까지 개선해야 한다.

[한 걸음 구간](all_bases/notes/rivers/CutColors.md)은 긴 구간의 모든 합류류를 짧은 구간에서 포착한다. 정리에 적힌 위치와 이동량 조건 아래 거의 모든 $x$에 대해 $[x,T_e(x)]$의 양쪽을 조금 잘라내도 이전까지 나타난 모든 합류류가 남는다. 이로부터 $d=h$에서 폭 $1+(D+1)h$ 이하의 구간만 조사하는 대안이 나온다. 각 라벨에서 출구가 하나인 구간의 비율이 무한히 많은 높이에서 일정한 양수 이상이면 충분하다.

### 고정 이동량에서 불변량이 구분할 수 있는 범위

**[불변량의 자릿수 행렬](all_bases/notes/rivers/InvariantMatrix.md)**은 출구 수와 다른 의미의 랭크를 사용한다. $c(T_e(x))=c(x)$인 함수를 놓고, 앞 $h$자리 $u$와 뒤 $h$자리 $v$에 대해 $c(ub^h+v)$를 행렬로 만든다. 같은 라벨의 두 시작점을 이 함수가 구분하면, 그 행렬의 선형대수적 랭크는 모든 충분히 큰 $h$에서 적어도 $(\log\log h)^{1/14}$의 상수배가 된다. 접두부마다 색이 달라지는 이웃쌍이 필요하지만 한 접미부가 그런 변화를 보이는 접두부는 드물다는 사실을 이용한다.

따라서 유한 상태로 계산되는 불변량이나 고정된 크기의 행렬을 자릿수마다 곱해 얻는 불변량은 두 배 순환보다 강을 더 세밀하게 분류할 수 없다. 실제 합류류의 지시함수도 불변량이지만, 그 함수의 행렬 랭크가 유계라는 증명은 아직 없다.

**[두 국소 이동량을 이용한 강화](all_bases/notes/rivers/TwoLocalDrifts.md)**에서는 열 전체를 사용한다. 같은 라벨의 두 점이 다른 합류류에 속한다면, 그중 한 합류류의 지시함수에 대해 행렬 랭크가 적어도 $\log h$의 상수배로 커진다. 두 접두부에서 같은 색끼리 묶은 분할이 특정 구간에서 일치한다고 가정하면 두 이동량 중 하나를 골라 진행해도 그 구간 안에서는 색이 보존된다. 이 선택으로 위상을 맞춘 뒤 마지막 경계를 원래 이동량으로 건너면 모순을 얻는다. 자유로운 이동량 선택은 분할이 같다는 가정에서만 허용된다. 실제로 그 분할이 일치하는 경우가 무한히 많다는 증명이 남아 있다.

### 희소한 행에서만 보정하는 방법

[희소한 행을 이용한 위상 정렬](all_bases/notes/rivers/SparseControl.md)은 모든 진법에 공통인 새 충분조건을 준다. 진법에 따라 충분히 큰 상수 $u$를 정하고 $P=b^r$, $A=P-D(r+u)$, $Q=b^{2r+u}$로 둔다. 행 번호 $i$가 $s_b(i-1)\le Du+27D$를 만족할 때만 음의 좌표에서 양의 좌표로 옮기는 보정을 허용하면, 필요한 위상에 맞춰 마지막 구간에 도달할 수 있다. 실제 강에 적용하려면 보정 전후의 두 위치가 같은 합류류에 속한다는 조건을 별도로 증명해야 한다.

**첫 경계에서의 한계.** 보정이 필요한 곳 근처에서 간격 $m$인 이웃쌍 중 첫 걸음 뒤에도 순서가 유지되는 쌍을 고르면 후보는 $O_b(r^{Du+27D+1})$개다. 그러나 주기 $\ell>1$이면 경계 $Q$에서 첫 출구가 서로 다른 쌍은 반례 여부와 관계없이 반드시 남는다. 같은 출발점에서 한 걸음 차이로 끝나는 두 보정 경로의 위상이 다르기 때문이다. 앞서 제시한 후보 전체의 첫 출구 일치 조건은 이 경우 충족할 수 없다. [작은 모형의 보정 검산](all_bases/notes/rivers/verify_sparse_control.py)은 보정 전후의 실제 합류까지 보장하지 않는다.

[하나의 목표 위상과 걸음 수 차이](all_bases/notes/rivers/SingleTarget.md)에서는 목표 위상 하나를 고정한다. 반례가 있다면 모든 충분히 큰 $r$에서 희소한 행 하나로부터 $c_bP$걸음 동안 보정 없이 음의 좌표에 머무는 궤도가 있다. 그 구간의 각 행에서 같은 위상의 작은 비음수 좌표를 어느 것으로 골라도 실제 강에서 영원히 합류하지 않는다. 처음 $r^C$걸음에 쓸 시계 정보는 $O_{b,C}((1+\log r)^{Du+27D})$종류로 압축할 수 있다. 단, 두 궤도가 같은 걸음 수에 만나는지만 검사하면 목표를 하나로 고정해도 반드시 후보가 남는다.

**남은 충분조건.** 각 후보에서 비교할 쌍 하나만 고른 뒤 실제 강에서 서로 다른 걸음 수로도 합류를 허용한다. 라벨마다 무한히 많은 $r$에서 이 쌍들이 모두 합류하면 추측이 성립한다. 모두 합류할 때는 걸음 수 차이들의 최대공약수가 정확히 $\ell$이고, 적어도 한 쌍은 한쪽에서 $c'_bP$걸음보다 많이 필요하다. [작은 정수 모형](all_bases/notes/rivers/verify_single_target.py)에서 이 최대공약수 관계를 확인했다. 일반적인 합류 시점의 상계는 아직 얻지 못했다.

### 행 경계 주위의 실제 합류

[행 너비에 비례하는 구간의 합류](all_bases/notes/rivers/LinearWindows.md)는 보정 없이 특정 구간의 합류를 보인다. $P=b^r$, $N=b^{r-\kappa}$, $\kappa\ge28$로 두고 첫 구간의 이동량을 $A=P-D(r-\kappa)+h$로 잡는다. 행 번호의 자릿수 합이 일정한 상한 이하이면 행 경계 오른쪽에서 길이 $cP$인 구간을 쓸 수 있다. 오른쪽에서는 $P$보다 작은 거듭제곱을 기준으로 보수를 취해 첫 부호 전환을 강제한다. 왼쪽에서는 깊이의 증가를 막는 상계를 그대로 유지한다. $1\le i\le N/2$인 모든 행에서 왼쪽으로도 $P b^{-C\sqrt{r\log(2+r)}}$만큼 합류 범위를 확보한다.

[넓은 행에서의 합류](all_bases/notes/rivers/BroadRows.md)는 큰 진법에서 위 구간을 확장한다. $\epsilon>0$을 먼저 고정하고 충분히 큰 $b$에서 라벨 하나를 지정하면 한 행의 앞 $1-\epsilon$ 비율을 쓸 수 있다. 모든 라벨에 한꺼번에 적용하는 비율도 $17/24-\epsilon$까지 보장한다. $P=b^h$에 대해 행 번호 $0\le i\le P b^{\lfloor\gamma\sqrt h\rfloor-1}$ 전체에 적용하며 $0<\gamma<\sqrt{2/(b-1)}$이다. 한 행 안에서는 같은 위상이 합쳐지고, 다른 행끼리는 행 번호만큼 걸음 수를 보정한 위상이 같아야 지정된 시각에 합쳐진다. 이 논증은 5절의 전 높이 임계값을 쓴다.

[도약점을 이용한 양쪽 구간](all_bases/notes/rivers/RowMargins.md)은 모든 $b\ge11$에서 쓸 수 있다. $P=b^h$로 놓으면 자연밀도 1의 높이에서 첫 행의 오른쪽으로 $(b-\lceil b/3\rceil-\lceil3b/8\rceil)P/b$만큼, 이후 행의 왼쪽으로 $P b^{-(\log_b^* h)/(b-1)-O_b(1)}$만큼을 포함한다. 감소하는 시계의 최대 높이가 한 단위의 계수 차이로 크게 뛰는 곳을 골라, 같은 실제 궤도 안에서 각 행의 입력을 다음 블록의 짧은 구간으로 보낸다. 행 번호로 보정한 위상이 같으면 실제로 만난다. 모든 궤도가 이 구간에 든다는 주장이나 다른 위상의 합류는 별개다. [검산](all_bases/notes/rivers/verify_row_margins.py)은 두 보수 시계와 마지막 입력의 차이 등을 확인한다.

[등식의 임계 계수에서 실제 행으로](all_bases/notes/rivers/CriticalRowWindows.md)는 모든 $b\ge11$에서 한 라벨의 음의 회전 궤도별 $a_{\rm f}$의 최솟값을 $c$로 놓는다. $\Delta=\lceil b/3\rceil-c$이면 첫 행의 앞 $(1-\Delta/b)P$와 다음 행 직전의 폭 $W=P b^{-\lceil(\log h)^{1/2+\epsilon}\rceil}$가 같은 작은 출구 구간으로 간다. 이번에는 한 걸음을 더 쓰는지 나타내는 비트도 위상 보정에 들어간다. 이 구간을 모두 피하는 초기 깊이는 $[W,\Delta P/b)$에 놓여야 한다. $\Delta=0$이면 영구 합류류 수는 주기 이하이고, 서로 다른 보정 위상까지 하나로 합치는 일은 남는다.

[한 이동량에서 행 경계 양쪽의 합류](all_bases/notes/rivers/BandRows.md)는 $b\ge128$에서 위상을 보정하면 한 이동량만으로 양쪽에서 행 간격에 비례하는 폭을 처리한다. $b\ge256$에서는 재설정 뒤의 허용 깊이를 매번 $j$에서 $\lceil3j/10\rceil$로 줄여 왼쪽 폭을 행 간격의 $1/150$보다 크게 잡는다. 아직 창 밖의 진입과 서로 다른 보정 위상의 합류를 모두 보이지는 못했다.

[거듭제곱 시각을 고른 뒤 실제 이동량 바꾸기](all_bases/notes/rivers/PowerActivation.md)는 $b\ge11$에서 각 궤도별로 예외 시각을 센다. 거듭제곱의 $q$배까지 관찰하면 다음 이동량의 나머지도 고를 수 있다. 짧은 검사 $R_h$에서 주기보다 많은 합류류가 가능하려면 모든 큰 $h$에서 $R_h\gg_b h^{1/(2p+2)}$여야 한다. 같은 자릿수 합을 갖는 중심들에는 이동량을 상수만큼 바꾸는 방법도 있다. 한 번 줄인 뒤 임의로 같은 작업을 반복할 수 있는지는 남는다.
[모든 중심에 한 번에 적용하는 방법](all_bases/notes/rivers/SparseCenters.md)은 $b\ge128$에서 위상 주기 $\ell$에 대해 $\gcd(b,\ell)\le b/7$을 증명한다. 궤도를 옮길 때 더하는 자릿수 합이 작아져, 필요한 중심을 속도 $b^3$의 한 계수 구간에 전부 넣을 수 있다. 이동량을 자릿수와 무관한 상수만큼 낮추면 지수 $2h+O_b(\sqrt h)$에서 서로 다른 첫 출구 수가 $O_b(1+R_h/\sqrt h)$다. $R_h$가 무한히 많은 높이에서 $O_b(\sqrt h)$이면 해당 라벨의 합류류는 모든 고정 이동량에서 유한하다. 두 검사의 이동량이 달라 이 감소를 그대로 반복할 수는 없다. [검산](all_bases/notes/rivers/verify_sparse_centers.py)에는 공약수 증명에 나오는 작은 정수 표가 포함된다.
[넘침 뒤의 거듭제곱 관측](all_bases/notes/rivers/PowerAfterHold.md)은 실제 궤도에서 정의한 임계값 $c$보다 1 큰 계수에서도 밀도 1인 높이들에 대해 같은 선택법을 준다. 한 번 넘치거나 부호가 바뀌면 그 뒤 각 구간의 끝에서 위치가 양 끝 중 하나에 가깝다. $c+1$에서 시각 0의 통과 조건까지 성립할 때 주기보다 많은 합류류가 남으려면, 서로 다른 첫 출구를 만드는 입력들이 $[b^j,b^{j+1})$ 꼴의 구간을 적어도 $h^{\beta-o(1)}$개 차지해야 한다. $\beta$는 $11\le b<256$에서 $1/4$, $b\ge256$에서 $1/2$이다. 이 통과 조건과 서로 다른 보정 위상의 합류는 별도 문제다.

[한 가지 가중치로 네 블록을 연결하는 조건](all_bases/notes/rivers/WeightedBridge.md)은 $b\ge11$에서 명시된 조건들로 한 라벨 전체의 합류를 준다. 첫 블록에서는 마지막 멈춤만 택하고, 시계 이동량을 줄일 때 한 걸음 늦으면 새 시계의 1에서 출발시킨다. 개별 임계 계수와 공통 계수가 모두 $c$로 같다면 속도 조건에는 $g-c\ge6$으로 충분하다. 임계 계수에서의 조기 통과와 식 (2)의 수치 조건은 여전히 필요하다.

[여러 블록 안에서 동시에 필요한 위상](all_bases/notes/rivers/LaunchRectangles.md)은 개별 임계 계수의 조기 통과 가정을 없애고 공통 계수 $C$에서만 조기 통과를 쓴다. 식 (1)의 수치 조건 아래 합류 실패가 있다면 연속 $N$개 블록에서 매번 $W$개의 위상을 골라, 그 모두에서 임계 속도 1을 얻지 못하는 큰 출발값이 동시에 있어야 한다. 각 블록의 궤도에서 $v_i=C-c_i>0$이고 그 출발값은 $Q/b^2$와 $v_iQ$ 사이에 있다. 목표에 조금 못 미치는 안정 기록이 있는 위상은 제외된다. 필요한 위상 배열 하나를 배제하면 그 라벨은 모든 드리프트에서 합류한다.

[처음으로 속도 1이 나타나는 계수](all_bases/notes/comparison/UnitWeights.md)는 식 (2) 아래 각 궤도에서 실제 속도 1을 달성하는 최소 계수 $a_i$와 유일한 안정 기록을 준다. $m_i=a_i-c_i>0$일 때 식 (3) 아래 늦은 출발의 상계에 $m_i+1$칸을 쓴다. 이만큼 폭을 더 허용하면 합류 실패에 필요한 위상은 전부 $a_i<C$인 궤도의 조기 도달 기록으로 제한된다. 공통 계수 $C$에서의 조기 통과와 폭 조건은 여전히 필요하다.

[목표 시각에 정확히 도달하는 경우](all_bases/notes/rivers/ZeroLeadRows.md)는 한 위상에 기록이 여럿 남아도 다음 구간으로 넘어갈 때의 위상 변화를 이용해 합친다. [반 행보다 넓은 합류 구간](all_bases/notes/rivers/HalfRows.md)은 $b\ge128$의 모든 영 아닌 라벨에 같은 드리프트 하나를 쓰며, 행의 왼쪽에서 $(\lfloor b/2\rfloor+1)P/b$만큼 떨어져 있어도 행 번호로 보정한 위상이 같으면 합류한다. $128\le b<4096$에서는 짧은 위상열과 가중치 부등식을 정수로 검산하며 $b\ge4096$에서는 공통 식을 쓴다. 덮이지 않은 구간과 서로 다른 보정 위상의 합류는 별도 문제다.

[한 궤도 안에서 두 간격으로 필요한 실패](all_bases/notes/rivers/OrbitRuns.md)는 반 행 정리를 실제 자리올림 뒤에 놓고, 그 앞에서 시계 간격 $P$ 및 $Q=P/b$로 같은 임계 점화식을 읽는다. 식 (2) 아래 한 라벨에서 합류하지 않는 강의 수가 그 주기보다 많으려면 두 간격으로 합계 $J$번의 실패가 동시에 필요하다. 중복을 허용하면 $J>b/2$이다. 특히 모든 $c_i\le0$이고 회전 궤도의 크기가 $b/4$ 이하이면 궤도마다 안정 미달 기록 하나로 주기 상계를 얻는다. 이 결론의 상계는 주기이고, 한 개로 줄이는 문제는 남는다.

[늦은 빠른 출발의 30% 상계](all_bases/notes/comparison/FastDelay.md)는 $b\ge128$, $g_i-c_i\le0.68b$에서 성립한다. [멈춤 전후의 두 속도](all_bases/notes/rivers/BothSpeeds.md)는 이 결과를 합류 자체에 적용한다. 공통 조기 통과와 명시된 수치 조건 아래, 임계 계수 차이가 한 단위 이내일 때 합류 실패에는 멈춤 뒤의 속도 1 실패와 직전 궤도의 속도 $b$ 실패가 정해진 위상 차이로 동시에 필요하다. 두 단위 이상 차이가 나면 추가로 배제할 경우가 식 (5)에 남는다. 이 조건들을 모든 진법에서 보인 단계는 아니다.

[빠른 출발의 하한과 기록 개수](all_bases/notes/comparison/WideFast.md)는 위의 속도 $b$ 실패에 필요한 출발값을 $Q/20$ 초과에서 $7Q/8$ 초과로 높인다. 별도로 $b\ge128$에서 회전 궤도 하나의 첫 속도 $b$ 기록 수는 계수 차이와 무관하게 $(b-1)/2$ 이하이다. [빠른 기록의 전이](all_bases/notes/comparison/FastChains.md)는 이 둘을 결합해 계수 조건을 만족하는 각 궤도에서 특정 중간 끝값이 없는 높이가 양의 비율임을 보인다. 합류를 설계한 높이에서도 같은 배제가 필요하다.

[멈춤 시각을 한 자리 더 좁히는 법](all_bases/notes/rivers/ShortRelease.md)은 계수 조건 아래 멈춤 시각의 허용 폭을 $P/b^2$에서 $P/b^3$으로 바꾼다. [서로 다른 위상의 실패를 세는 법](all_bases/notes/rivers/DenseEntry.md)은 이 좁은 폭으로 각 위상에 서로 다른 전이 성분이 필요함을 보인다. §5에서는 $b\ge128$과 식 (7)의 계수 범위, 한 단위 차이, 공통 조기 통과 조건 아래 조기 도달 표에 모든 경로가 들어가는 높이가 양의 비율임을 얻는다. 이때 [LeadGraph](all_bases/notes/rivers/LeadGraph.md)의 그래프가 완전 그래프이면 그 라벨 전체가 합류한다. 아직 모든 라벨에서 계수·통과 조건과 마지막 합류를 보이지 못했다.

[짧은 구간의 상계](all_bases/notes/comparison/CellCeiling.md)는 $b\ge128$에서 계수 $\lfloor b/2\rfloor+4$까지 적용된다. 시간의 자릿수가 3, 4, 5개인 구간 중 하나에서 허용 초기 높이를 유지하는 상계를 얻는다. [128부터 4095까지의 정수 검사](all_bases/notes/comparison/verify_cell_ceiling.c)와 [4096 이상 전체에 대한 한 번의 검사](all_bases/notes/comparison/verify_uniform_ceiling.c)를 분리했다. 이 명제 자체는 짧은 구간에 대한 결과다.

[긴 구간의 하강](all_bases/notes/comparison/DeepPassage.md)은 너무 빠른 통과를 가정하면 위치에 한 자리를 더할 때마다 시간의 자릿수 합이 두 단위 이상 늘어남을 보인다. [짧은 구간으로의 사영](all_bases/notes/comparison/MeshPassage.md)은 남는 높이를 자릿수 합이 3 이하인 위치 이동으로 덮는다. [한 단위 추적](all_bases/notes/comparison/MeshTracking.md)은 이 두 결과와 [작은 역방향 계산](all_bases/notes/comparison/verify_mesh_passage.py)으로 $b\ge128$에서 첫 빠른 계수 $g$의 기록표에 도달 기록이 하나라도 있으면 $g+1$의 하한을 얻는다. 도달 기록이 없는 경우는 DenseEntry의 조건에서 이미 제외된다.

[바로 위 계수의 빠른 도달표](all_bases/notes/comparison/NextFastTable.md)와 [같은 최종 위상에서 여러 자리를 세는 방법](all_bases/notes/rivers/WrapWindows.md)을 결합하면 [빠른 실패의 역전이](all_bases/notes/rivers/FixedFastTransfer.md)를 $b\ge1024$의 명시적 조건 아래 적용할 수 있다. $g\ge\lceil b/3\rceil$, $g-c\le0.60b$이고 직전 위상 궤도가 $[g+1,(D+g-1)/2)$와 만나면 $g$에서 모든 충분히 큰 출발이 성공한다. 안쪽 후보는 같은 구간에서 4%를 넘고, 바깥 실패는 최종 위상을 하나 고정할 때 3.5% 미만이다. 해당 궤도들에 이 조건을 대입하면 조기 도달 시각 간격의 가정이 사라진다. [검산](all_bases/notes/rivers/verify_wrap_windows.py)은 구간의 폭과 위상 계산을 다룬다. 공통 조기 통과와 계수의 가정 등은 여전히 남는다.

[다음 도달 시각까지 세는 논증](all_bases/notes/rivers/FixedBaseWindows.md)은 같은 조건에서 적용 범위를 $b\ge128$까지 낮춘다. 서로 다른 두 자리에서 같은 기록과 남은 시간이 반복된다면 바로 다음 구간의 경로가 평행이동하므로 첫 도달 시각도 같다. 실패에 필요한 두 시각 구간은 서로 겹치지 않는다. 안쪽에서는 재출발 구간의 양 끝을 쓴다. [정수 검증](all_bases/notes/rivers/verify_fixed_base_windows.py)에서 높이 비율의 여유는 $g\ge6$만 쓴 현재 검증에서 최소 약 0.80%포인트다. 진법마다 실제 계수와 공통 통과 조건을 판정한 결과는 아니다.

[네 단위 위에서의 생존](all_bases/notes/comparison/FourUnitSurvival.md)은 $b\ge128$에서 위상 순서를 지킨 상계의 성장 임계값을 $a_0$라 할 때, $a_0+4$ 이상에서 모든 충분히 큰 출발이 양수로 남고 속도의 하극한도 양수임을 보인다. [검산](all_bases/notes/comparison/verify_four_unit_survival.py)은 서로 다른 시각·위치의 자리올림과 추적 폭을 검사한다. 따라서 앞 정리의 $g\ge\lceil b/3\rceil$ 대신 $g-c\ge4$로 충분하다. 이 결과만으로 속도 1의 마감까지 보장되지는 않는다.

[상대 오차가 있는 추적](all_bases/notes/comparison/FractionalTracking.md)은 유한한 높이의 근접 도달을 더 큰 모든 높이에서 유계 오차의 도달로 바꾼다. [빠른 속도의 유한 판정](all_bases/notes/comparison/FastTrialGap.md)은 $b\ge128$에서 각 회전 궤도의 첫 계수 $g_i$를 연속한 다섯 정수 안에 놓으며, $g_{i-1}\le g_i+5$를 준다. [속도 1의 판정](all_bases/notes/comparison/UnitMesh.md)은 식 (1)의 가중치 조건과 속도 1 직선의 존재 아래 같은 폭을 얻는다. 두 판정은 종료 범위가 명시된 이론적 결과다. [검산](all_bases/notes/comparison/verify_fractional_tracking.py)은 지수와 좌표 변환을 확인하며, 그 거대한 높이 전부를 열거하지 않는다.

[이웃 궤도의 제약](all_bases/notes/comparison/AdjacentFast.md)으로 실패에 필요한 빠른 계수열은 한 번에 최대 1까지만 내려간다. [이진 주기별 분류](all_bases/notes/rivers/BinaryReturns.md)는 $b\ge128$에서 식 (1)의 공통 통과와 계수 조건을 전제로 개별 위상 검사를 없앤다. 음의 안정 리프트에서 이진 최소 주기에 0이 한 번 나오는 계열, 부호를 붙인 2의 거듭제곱 계열, 41개 라벨만 남는다. 특히 $b\ge547$이고 주기가 $2\lceil\log_2(b-1)\rceil$보다 길면 이 가정 아래 합류한다. [첫 구간](all_bases/notes/rivers/verify_binary_returns.py)과 [가운데 구간](all_bases/notes/rivers/verify_binary_returns.c)은 나머지의 산술 조건만 검사하고, 큰 구간은 이진 전개로 증명한다.

[동시에 여러 접두부를 붙이는 논증](all_bases/notes/comparison/IntervalLift.md)은 작은 거듭제곱에서 먼저 합친 뒤 이후의 각 접두부마다 성공하는 시작값을 따로 사용한다. [한 구간 이상 이른 멈춤](all_bases/notes/rivers/EarlyRelease.md)은 이 방법으로 $b\ge128$, $0.32b\le g_i-c\le0.38b$에서 공통 조기 통과 계수 차이 $C-c$를 3까지 허용한다. 식 (2)의 연속 궤도 조건이 필요하다. [검산](all_bases/notes/rivers/verify_early_release.py)은 시간 한 칸의 보정과 마지막 재출발 높이를 다룬다.

[마지막 재설정](all_bases/notes/comparison/LastReset.md)에서는 작은 구간마다 합류를 증명할 필요가 없다. 마지막으로 경계를 넘은 구간에서 가능한 끝값의 개수를 고정된 진법에 따라 제한하면 충분하다. [높이를 바꾸는 논증](all_bases/notes/rivers/VariableHeights.md)은 이 끝값 각각에 대해 실패하는 높이를 제외하고도 공통으로 쓸 수 있는 높이가 남음을 보인다. $b\ge128$, $g_i-c\le0.60b$에서 공통 조기 통과와 식 (1)의 가중치·너비 조건을 가정하면, 실패 시 식 (4)의 연속 위상 제약을 얻는다. $C-c$에 따로 상수 상한을 두지 않는다. [검산](all_bases/notes/rivers/verify_last_reset.py)은 부호, 위상, 수치 여유와 두 단계의 접두부 이동을 확인한다.

[마지막 위상을 거꾸로 읽는 방법](all_bases/notes/rivers/BackwardPhases.md)은 BinaryReturns의 계수와 공통 조기 통과 가정 아래 모든 예외 라벨을 제외한다. 이진 주기에 0이 한 번 나오는 계열과 부호를 붙인 거듭제곱 계열에는 마지막 몇 걸음을 거꾸로 복원할 때 생기는 빈틈을 쓴다. 주기 전체를 보지 못하는 42개 라벨은 [목록 생성](all_bases/notes/rivers/verify_backward_phases.py)과 [역방향 점화식 검사](all_bases/notes/rivers/verify_backward_phases.c)로 제외한다. 위상 조건을 따로 확인할 필요가 없어졌다. 식 (5)의 나머지 가정을 모든 진법에 대해 증명하는 문제가 남는다.

[위상 순서에 따른 빠른 계수 하한](all_bases/notes/comparison/OrderedCharge.md)은 $b\ge11$에서 위상과 일의 자리를 함께 쓰는 부등식을 준다. $64\le b<128$에서 영 아닌 라벨 272개를 비교했다. 매 걸음 위상을 자유롭게 고르게 한 경우와 실제 순서대로 강제한 경우에 $g_i$의 인증 하한을 $b$로 나눈 평균이 각각 0.1303과 0.3439였다. 이 값은 $g_i-c$의 하한과는 구별된다. [정수 검사](all_bases/notes/comparison/verify_ordered_charge.c)와 [비교표 생성](all_bases/notes/comparison/verify_ordered_charge.py)은 11부터 256까지의 모든 영 아닌 라벨을 포함한다.

[두 자리 비교와 공통 조기 통과](all_bases/notes/comparison/DigitWitness.md)는 시계에 가까운 보조 경로를 한 단위 높은 계수에서 추적한다. 마지막 여섯 구간은 목표까지 남은 거리를 계산해 통과를 확인한다. $128\le b\le256$의 영 아닌 라벨 742개에서 전부 공통 계수를 얻었다. [정수 계산](all_bases/notes/comparison/verify_digit_witness.c)에서 쓴 3자리 검사는 655개 라벨에서 성장 임계값 하한을 높였다. [별도 검산](all_bases/notes/comparison/verify_digit_witness.py)은 부호 있는 자리 계산과 큰 자리올림을 다룬다.

[궤도별로 입구의 폭을 달리한 결과](all_bases/notes/rivers/RadixBand.md)는 $128\le b\le256$의 129개 진법 가운데 120개에서 모든 라벨의 합류를 준다. 나머지 9개 진법에서 이 조건을 통과하지 못한 라벨은 12개다. [위상 검사](all_bases/notes/rivers/verify_radix_band.c)와 [가중치 검사](all_bases/notes/rivers/verify_radix_band.py)를 결합한 손증명 후보이며, 256을 넘는 모든 진법에 대한 결론은 별개다.

[128부터 256까지의 전 범위](all_bases/notes/rivers/FullBand.md)에서는 좋은 궤도에서 늦게 경계를 넘으면 다음 입구의 폭을 두 칸 더 줄일 수 있다. 이 사실을 연속 실패 구간의 첫 블록에 적용하고 두 가중치를 구간마다 비교하면 앞의 12개 라벨이 모두 처리된다. 따라서 이 129개 진법은 모든 시작값과 드리프트에서 합류 판정의 손증명 후보가 있다. [통합 검증](all_bases/notes/rivers/verify_full_band.py)은 앞의 세 프로그램을 이용하며, 더 큰 진법은 [별도의 구간별 논증](all_bases/notes/rivers/From128.md)이 담당한다.

[두 자리 시계 이동으로 위상을 덮는 증명](all_bases/notes/rivers/PhaseCover.md)은 $j+r\le K$인 $jb+r$칸만큼 출발 시각을 옮겨 한 증인을 여러 위상에서 쓴다. 같은 나머지를 빼고 나면 실제 덮이는 위상 수가 정해진다. [탐색](all_bases/notes/rivers/search_phase_cover.c)에서 제안한 계수와 덮개를 [독립 검증기](all_bases/notes/rivers/replay_phase_cover.c)로 확인한다. 128∼256에서 742개 중 709개는 이 방법으로 인증하고 33개는 종전 탐색을 거쳐 통합 검증한다. [실행 스크립트](all_bases/notes/rivers/verify_phase_cover.py)의 34개 큰 진법 표본에서는 297개 라벨이 통과했다. 표본 사이의 진법은 이 결과에 포함되지 않는다. 전체 위상을 한 번씩 훑으면 상한 $T$까지 대략 $T^4/6$번의 갱신이 필요하다.

[점프별 연속 구간 계산](all_bases/notes/rivers/PackedCharge.md)은 일의 자리에서 올림이 생기는 지점을 기준으로 둘로 잘라 같은 순서의 수들을 함께 처리한다. [C 구현](all_bases/notes/rivers/packed_charge.c)과 [통합 검산](all_bases/notes/rivers/verify_packed_charge.py)으로 기존 계수와 비교할 수 있다. [두 자리 전이 구간](all_bases/notes/rivers/DigitBlocks.md)은 한 증인을 확인할 때 높이와 시계가 달라도 자릿수 합의 차이가 같은 구간을 재사용한다. 전체 전이표를 만들 때의 이론적 복잡도와 실제 [작은 캐시 구현](all_bases/notes/rivers/digit_blocks.c)의 측정치를 구분했다. [재생 대조](all_bases/notes/rivers/verify_digit_blocks.py)와 [전이표 검사](all_bases/notes/rivers/verify_dyadic_blocks.py)는 각각 같은 결과를 직접 다시 계산한다.

[이진 주기에서 얻는 두 간격](all_bases/notes/comparison/BinaryWidth.md)은 모든 영 아닌 안정 순환에서 $R=\lceil\log_2(b-1)\rceil$일 때 $\Xi+\Lambda\ge\min(1/24,1/(2R))$를 준다. 조화 척도에서 보장하는 길이가 $b/(\log b)^3$ 차수에서 $b/(\log b)^2$ 차수로 늘어난다. [빠른 계수의 계산 없는 하한](all_bases/notes/comparison/FastFloor.md)은 실제로 이어지는 이진 블록마다 한 단계의 이득을 더해 $g_i>b/\max(12,R)-26$을 보인다. 두 결과는 진법별 검사를 쓰지 않는 손증명 후보이며 [산술 확인](all_bases/notes/comparison/verify_binary_width.py)은 공통 상수만 다룬다. 모든 진법에 대한 공통 조기 통과와 최종 합류까지는 아직 남았다.
[빠른 계수와 순환 평균의 관계](all_bases/notes/comparison/FastMoment.md)는 $b\ge128$에서 $g_i>-b\Lambda+b/(24R)-2\sqrt b\log b$를 준다. 이진 표현에서 같은 비트가 세 번 이상 연속되면 마지막 세 자리에서 추가 이득을 얻는다. 긴 구간이 드문 경우에는 정수까지의 평균 거리 자체가 커진다.

[가장 짧은 간격과 그 이웃](all_bases/notes/rivers/CircularReturns.md)은 $b\ge128$에서 합류 실패에 필요한 위상 배열을 라벨별 검사 없이 배제할 수 있는 길이를 준다. 전체 순환에서는 0 사이의 최소 간격이 변할 수 있는지를 양옆의 나눗셈 조건으로 판정한다. 순환의 일부만 보아도 간격이 감소하는 지점마다 그 앞의 간격이 엄격하게 커진다. [산술 확인](all_bases/notes/rivers/verify_spacing_bounds.py)은 이 공통 부등식의 끝값만 다룬다. 이 결론을 쓰려면 아직 동역학에서 식 (2)만큼 긴 구간과 공통 조기 통과를 확보해야 한다.

[회전 궤도별 진입 조건](all_bases/notes/rivers/CompactEntrance.md)은 $128\le b<2^{18}$에서 필요한 연속 실패 검사의 수를 최대 49개로 줄인다. 같은 회전 궤도 안의 모든 대표가 하나의 계수를 공유해야 하므로, 각 대표가 요구하는 계수 구간의 교집합만 남긴다. 49개보다 많은 회전 궤도가 있는 순환에서는 [이 조건을 만족하는 연속 구간](all_bases/notes/rivers/orbit_streaks.c)이 가장 길어도 48이었다. 나머지는 순환 전체를 다루는 정리를 쓴다. 공통 조기 통과와 두 임계 계수 사이의 간격을 확보해야 합류 결론이 나온다.
[계수 차이 허용 범위 확대](all_bases/notes/rivers/WiderGap.md)는 $b\ge10000$에서 조건부 합류 판정에 허용되는 $g_i-c$의 상한을 $0.60b$에서 $0.68b$로 높인다. 늦은 출발이 갈 수 있는 거리의 비율을 $0.30$에서 $0.20$으로 줄이고 작은 쪽 높이의 선택 구간을 조정한다. 이로써 [한 가지 비용 오차에서 합류까지](all_bases/notes/rivers/SingleCost.md)에서는 모든 영 아닌 라벨에 같은 크기의 오차만 요구하면 된다.
[명시적 하한이 있는 증명](all_bases/notes/rivers/EffectiveTail.md)은 이 환원의 앞부분에 필요한 두 부등식을 $b\ge2^{256}$에서 확보한다. 진법을 고른 뒤에만 ‘충분히 큰 높이’를 택하므로, 그 높이를 수치로 정하지 않아도 시작점과 이동량에 제한이 없다.
[여덟 자릿수 단계의 비교](all_bases/notes/rivers/EightScales.md)는 처음의 명시적 하한을 $2^{128}$까지 낮춘다. 주기가 $b/2^{38}$ 이하이면 정밀도 $2^{-20}$, 그보다 길면 $2^{-11}$을 쓴다. [유리수 검산](all_bases/notes/rivers/verify_eight_scales.py)에는 두 선택에 대한 질량 부등식과 셀 오차가 들어 있다.
[자릿수 단계를 일곱 또는 여덟으로 정하기](all_bases/notes/rivers/SevenOrEight.md)는 $2^{96}\le b<2^{128}$을 채운다. 순환 길이가 $b/2^{24}$ 이하이고 첫 단계 임계 구간의 폭이 $1/32$ 이하일 때만 일곱 단계를 쓴다. [검산](all_bases/notes/rivers/verify_seven_or_eight.py)은 짧은 주기에서의 두 정밀도와 긴 주기에서의 정밀도를 확인한다.
[주기 경로를 이용한 합류 판정](all_bases/notes/rivers/PeriodicBarrier.md)은 마지막 한 단계의 장시간 평균을 없애 $2^{80}\le b<2^{96}$을 처리한다. 주기가 길면 첫 단계의 평균만 균일 분포로 비교하고, 실제 궤도의 위상과 라벨은 그대로 둔다. [검산](all_bases/notes/rivers/verify_periodic_barrier.py)은 계산 오차와 상계가 서로 겹치지 않는지를 확인한다.
[속도 차이의 적분을 이용한 합류 판정](all_bases/notes/rivers/IntegratedComparison.md)은 $2^{64}\le b<2^{80}$을 처리한다. 순환 하나를 임의로 잡고 길이와 처음 폭에 따라 계수를 고른다. [공통 격자 확인](all_bases/notes/rivers/verify_integrated_comparison.py)의 일곱 줄은 수치 부등식에 필요한 공통 범위를 다룬다. 개별 진법이나 라벨을 나열하지 않는다.
[마지막 비교를 필요한 구간에 제한하기](all_bases/notes/rivers/CentralComparison.md)는 $2^{56}\le b<2^{64}$을 채운다. 긴 순환의 첫 자리는 위치를 고정하지 않고 움직이는 경로를 직접 쓴다. [계수와 오차 검산](all_bases/notes/rivers/verify_central_comparison.py)은 일반 비교와 음수에서 올라오는 직선 구간을 분리한다.

[자리 사이에서 정확히 이어지는 비용](all_bases/notes/comparison/TransportCost.md)은 $H=(\delta+t-X)/(b-1)$을 사용한다. 한 자리를 내려가면 비용이 정확히 $H+\{t\}-X+m$이 된다. 이 양이 정해진 쪽에 머무는 한 주기 수를 미리 제한할 필요가 없고, 속도가 0인 구간을 한꺼번에 통과시킬 수 있다.

[기울기 방향을 이용한 위상 평균](all_bases/notes/comparison/SlopeAverage.md)은 기준 경로의 방향이 정해진 구간에서 두 시간 주파수 중 한 부호만 작아질 수 있다는 점을 쓴다. [비용 변환을 쓴 합류 논증](all_bases/notes/rivers/TransportComparison.md)은 이 추정과 위의 항등식을 결합해 $2^{48}\le b<2^{56}$을 채운다. 처음에는 매우 작은 증가량을 보장하고, 높이가 0.001에 이르면 더 큰 증가량으로 바꿔 올림 뒤의 복구를 앞당긴다. [검산 코드](all_bases/notes/rivers/verify_transport_comparison.py)는 라벨과 진법을 열거하지 않고 실수 구간의 양 끝에서 필요한 부등식을 검사한다.

[새 위상 평균](all_bases/notes/comparison/TaperedAverage.md)은 위상 증가량이 0 근처에 오는 항에 삼각형 가중치를 주고, 시간과 높이의 변화에서 얻는 속도 차이를 따로 적분한다. [전체 합류 판정](all_bases/notes/rivers/TaperedComparison.md)에서 짧은 순환은 여러 자리의 경로를 동시에 쓰고, 긴 순환은 네 번째 임계 구간 폭 $d_4$에 따라 갈린다. $d_4\le0.00025$이면 거기서 멈춘다. 더 크면 $d_4/d_3$이 속도 차이의 하한이 되므로 비교를 한 번 더 진행한다. [검산](all_bases/notes/rivers/verify_tapered_comparison.py)은 각 구간의 양 끝을 사용한다.

[진법 $2^{38}$부터의 두 경로](all_bases/notes/rivers/VariationComparison.md)는 $\ell\le b/2048$이면 [한 바퀴 길이의 구간을 움직여](all_bases/notes/comparison/SlidingAverage.md) 자릿수 경로 전체를 비교한다. $\ell>b/2048$이면 [기울기의 총변동](all_bases/notes/comparison/VariationAverage.md)을 이용해 경로가 정수 시각을 지날 때마다 같은 오차를 더하는 일을 피한다. [검산](all_bases/notes/rivers/verify_variation_comparison.py)은 두 범위가 만나는 지점과 임의 높이의 올림 뒤에 다시 전진하기 위한 여유를 포함한다.

[회전 궤도마다 다른 입구 폭](all_bases/notes/rivers/OrbitWidth.md)을 쓰면 한 블록의 끝과 다음 블록의 시작에서 같은 궤도를 비교할 수 있다. 첫 단위 속도 계수 $a_i$를 끝까지 남겨 두면 $(a_i-c_i)+(C-a_i)=C-c_i$로 소거된다. 이에 따라 두 번째 가중치 부등식의 허용 지수는 극한에서 약 $0.4812$에서 $0.6931$까지 커진다. 첫 번째 부등식에서는 빠른 계수를 $C$와 비교해야 한다.

[하한 $2^{36}$의 증명](all_bases/notes/rivers/OrbitComparison.md)은 이 소거를 사용해 [두 가중치 부등식](all_bases/notes/rivers/verify_orbit_comparison.py)을 함께 확인한다. 과거의 조건부 하한과 숫자는 같지만, 여기서는 필요한 조기 통과와 높이 상계를 각각 유도한다.

[기준 시각을 옮기는 보조정리](all_bases/notes/comparison/ShiftedSeams.md)는 두 시계의 정수 부분이 한 칸 달라지는 구간을 이용해 누적 오차를 상쇄한다. [첫 자리 평균](all_bases/notes/comparison/DoubleAverage.md)에서는 같은 방향으로 움직이는 구간의 속도 역수를 쓴다. [하한 $2^{34}$의 증명](all_bases/notes/rivers/ShiftedComparison.md)에서는 처음에 얻은 높이가 두 배로 커질 때마다 더 큰 증가량을 보장해 올림 전의 시간 제한을 맞춘다.

[주파수 합의 구간 상계](all_bases/notes/comparison/FrequencyGrid.md)는 분모의 소인수를 줄인 뒤 각 주파수에서 실수 기울기 구간 전체를 덮는다. 기울기와 격자 간격을 같은 비율로 줄이면 두 함수의 값이 모두 커진다. 이 성질로 격자점 사이의 오차까지 제어한다. [정수 합산](all_bases/notes/comparison/frequency_grid.c)과 [검산 코드](all_bases/notes/comparison/verify_frequency_grid.py)는 진법과 라벨에 공통인 부등식을 확인한다.

[위상 평균의 중심을 맞춘 비교](all_bases/notes/comparison/CenteredAverage.md)는 위·아래 비교에 같은 함수를 쓴다. 두 방향의 허용 오차에 각각 평균 구간의 반지름만 더하면 된다. 영점이 이동하므로 속도 변화량의 증명에서 그 위치를 구간으로 다룬다. [검산 코드](all_bases/notes/comparison/verify_centered_average.py)는 순환 길이별로 필요한 오차를 점검한다.

[첫 회전 위의 네 자리 비교](all_bases/notes/comparison/LayeredProfile.md)는 아래 두 자리의 속도를 구한 뒤 나머지 네 자리를 한 번에 처리한다. 첫 출발에서는 오차보다 높이가 작을 수 있다. 그때는 첫 두 자리에서 높이 $0.9b^2$에 도달한 뒤 $0.8b^2$ 아래로 내려가지 못함을 따로 보인다. [검산](all_bases/notes/comparison/verify_layered_profile.py)은 출발과 복귀의 부등식, 자리 사이의 항등식을 다룬다.

[하한 $2^{30}$의 합류 증명](all_bases/notes/rivers/LayeredComparison.md)은 짧은 순환에서 서로 다른 위상을 이진 단어로 구별하고, $01$과 $001$에 가중치를 주어 한쪽으로 쏠릴 수 있는 정도를 제한한다. 긴 순환에서는 첫 회전 위의 네 자리 비교를 사용한다. [수치 조건](all_bases/notes/rivers/verify_layered_comparison.py)은 진법과 순환 길이를 나눈 21개 구간에서 검사했다.

[연속한 경계의 통과 시각](all_bases/notes/comparison/CrossingTimes.md)에서는 같은 구간에서 경계를 여러 번 넘을 때 앞서 쓴 시간을 다음 비교의 계수에서 뺀다. 전체 통과 시간의 하한을 한 단계 작은 비교에 다시 적용한다. [정수 검산](all_bases/notes/comparison/verify_crossing_times.py)은 이 과정을 유한 번 반복해도 충분함을 보인다.
[조화수로 통과 비용 합산하기](all_bases/notes/comparison/CrossingPotential.md)에서는 각 구간의 마지막 경계에서도 자릿수 합 조건이 남는다는 점을 쓴다. 같은 시계 구간에서 연속해 $k$번 넘는 데 필요한 최소 계수를 적분으로 묶어, 출발 높이에 따른 손실이 절반만 들어가는 부등식을 얻는다. [검산](all_bases/notes/comparison/verify_crossing_potential.py)은 임계값이 겹치는 경우와 적분 하한을 포함한다.

[늦게 들어온 궤도의 높이](all_bases/notes/rivers/DelayedWidth.md)를 첫 두 칸의 통과 여부에 따라 따로 추정한다. 이 결과와 통과 시각 하한을 결합하면, 가중치가 $e^{-\lambda}$이고 $b\lambda\ge18$일 때 허용하는 $\lambda(\Delta+N+3)$이 이전의 $\log 2$ 미만에서 $0.82$부터 $0.90$까지 커진다. 정확한 값은 $\lambda$의 크기에 따라 달라진다. 이 부등식을 적용하려면 여전히 공통 조기 통과 등 나머지 조건을 보여야 한다.
[조화수로 얻은 진입 조건](all_bases/notes/rivers/HarmonicEntrance.md)은 $q\ge160$과 $5\le j\le q/20$을 고르고 $\lambda\le1/q$, $b\lambda\ge\log q+4$로 놓는다. 이때 $\lambda(\Delta+N+3)$의 허용 상한은 한 식으로 정해지고, $q$가 커지면 1에 가까워진다. 예전 조건은 그 자체로 $b\ge180000$을 요구했다. 새 식은 $b=10000$에서도 적용 가능한 매개변수가 있다. [유리수 검산](all_bases/notes/rivers/verify_harmonic_entrance.py)에 쓴 예는 계수에 관한 가정의 예시다. 해당 진법의 합류를 결론내리려면 실제 계수와 공통 조기 통과를 따로 증명해야 한다.

[시계 이동으로 위상 맞추기](all_bases/notes/comparison/ClockMatching.md)는 한 주기 안에서 시계를 옮겨 두 정수 경로의 위상 순서를 맞춘다. 길이가 다른 두 구간의 증가량도 같은 총길이로 반복해 겹치는 조각마다 비교할 수 있다. [검산](all_bases/notes/comparison/verify_clock_matching.py)은 시계 이동과 구간 분할을 다룬다.

[빠른 비교식의 이동 오차](all_bases/notes/comparison/DriftPenalty.md)는 일의 자리 값을 $b$로 나눠 위상과 함께 추적하고, 지수함수의 접선과 실제 값의 차이를 써서 큰 이동의 영향을 상쇄한다. [검산](all_bases/notes/comparison/verify_drift_penalty.py)은 이동량 항등식과 세 종류의 오차를 확인한다.

[처음 두 복귀 비용의 간격](all_bases/notes/comparison/ReturnSeparation.md)은 한 주기에 움직이는 거리를 두 로그의 차이로 비교해 얻는다. 이 간격으로 위상을 맞추는 데 든 비용과 첫 출발의 손실을 감당한다. [검산](all_bases/notes/comparison/verify_return_separation.py)은 네 가지 오차 범위에서 양·음의 속도로 생기는 두 넓이를 비교한다.

[하한 $2^{28}$의 손증명 후보](all_bases/notes/rivers/ClockComparison.md)는 긴 순환에서 [주파수 구간 상계](all_bases/notes/comparison/verify_clock_average.py)를 쓰고, 중간 순환에서 위상 순서를 맞추고, 짧은 순환에서 첫 복귀 높이의 두 넓이를 써서 비용의 하한을 높인다. [가중치 조건 27개](all_bases/notes/rivers/verify_clock_comparison.py)를 각 구간에서 확인했다.

[시계의 정수 경계를 세는 방법](all_bases/notes/comparison/SeamVariation.md)은 구간 길이와 정수 경계의 수를 각각 추적한다. 경계마다 받는 이득과 그때만 발생하는 오차를 같은 횟수에 맞춘다. [검산](all_bases/notes/comparison/verify_seam_variation.py)은 새 상계를 비용 구간 전체에서 확인한다.
[주파수별 오차를 줄인 계산](all_bases/notes/comparison/ClippedFrequencies.md)은 합을 변형할 때 쓰는 함수가 일정해지는 구간을 만들어 그 안의 변화량 비용을 없앤다. 위상 주기가 약분될 때 가능한 격자 간격도 제한했다. [정수 합](all_bases/notes/comparison/clipped_frequencies.c)과 [유리수 검산](all_bases/notes/comparison/verify_clipped_frequencies.py)은 진법을 열거하지 않고 기울기와 격자 간격의 연속 범위를 덮는다.

[블록별 제곱합](all_bases/notes/comparison/BlockSpectrum.md)은 각 주파수에서 일어날 수 있는 최악의 오차를 동시에 더할 때 생기는 손실을 줄인다. 같은 시간 나머지에 속하는 표본을 먼저 묶고, 별도로 두 배 순환이 만드는 곱셈 잉여류 전체의 제곱합을 쓴다. 전자는 공명에 가까운 주파수의 개수 대신 그 제곱근만 지불하게 한다. 후자는 평균을 낸 함수가 일정 비율 이상 감소함을 보여 시간 이동 없이 누적 오차를 상쇄한다. 산술 텐서 기하학에서 공유 인덱스를 유지하는 방식을 참고했고, 실제 부등식은 유한 푸리에 변환의 직교성과 코시–슈바르츠로 증명했다. [유리수 검산](all_bases/notes/comparison/verify_block_spectrum.py)에서 $1/\sqrt b$의 계수는 $P<2$일 때 $76$에서 $36$으로, $2\le P\le3.01$일 때 $77.5$에서 $52.2$로 줄었다.

[누적 보상을 뺀 위상 이동](all_bases/notes/comparison/RewardShift.md)은 빠른 구간에서 처음으로 목표 상계를 넘어서는 경로를 택하고, 그 이전까지의 누적합을 위상 좌표에서 뺀다. 한 주기 안에서 이 좌표가 움직이는 데 드는 손실은 $r=\ell/(b-1)$에 대해 $r^2/6+O(r^3)$이다. 양 끝에서 잘린 부분은 별도로 처리한다. [검산](all_bases/notes/comparison/verify_reward_shift.py)에서 $2^{25}\le b<2^{26}$인 모든 주기에는 $g_*/b>\lambda-0.0195$가 성립하고, $b/\ell\ge8$이면 $0.0195$를 $0.0061$로 줄일 수 있다.

[하강 시각을 같은 격자에 맞추는 방법](all_bases/notes/comparison/RoundedDescent.md)은 각 높이를 처음 지나는 시각을 아랫자리 주기의 경계로 내림한다. 속도 상계가 커질수록 적분의 가중치가 줄어들어서, 중간 시각의 반올림 오차를 모두 더해도 양 끝의 오차 정도만 남는다. 같은 129개 구간에서 하강 오차가 $2620/B$에서 $150/B$로 줄었다.

[정수 점프 부등식](all_bases/notes/comparison/LatticeJump.md)은 빠른 구간의 계산에서 정수 점프를 그대로 남기고 지수 가중치의 기울기를 고른다. [이산 귀환](all_bases/notes/comparison/DiscreteReturn.md)은 시계를 한 칸씩 전진시키면서 높이에 실수 구간을 허용한다. 시작 위상마다 원점으로 돌아오는 경로를 얻은 뒤, 올라가는 부분과 내려가는 부분의 넓이에서 최대 높이를 제한한다.

[하한 $2^{27}$의 손증명 후보](all_bases/notes/rivers/OneCrossing.md)에서는 짧은 순환의 출발 조건을 한 칸 전진으로 줄였다. 복귀 경로가 끝나기 조금 전 너무 낮아지면 마지막에 반드시 음수가 되므로, 시간 이동 후에도 한 칸 위에 작은 높이가 남는다. [검산](all_bases/notes/rivers/verify_one_crossing.py)은 짧은 순환 10개 구간과 긴 순환 7개 구간의 조건을 다룬다.
[하한 $2^{26}$의 손증명 후보](all_bases/notes/rivers/SignedEntrance.md)는 첫 시각부터 음의 높이를 허용하는 비교 경로를 쓴다. 실제 궤도가 처음부터 정해진 시간 안에 음수가 되는 경우는 공통 진입 정리에서 이미 허용한다. 이 점을 이용해 맨 아랫자리의 별도 출발 논증을 생략했다. 첫 복귀의 손실 $1-q_1$도 $1/16$ 미만으로 줄였다. [검산](all_bases/notes/rivers/verify_signed_entrance.py)은 직접 비교 18개, 주파수 비교 14개, 위상 정렬 6개의 매개변수 구간을 확인한다.

[긴 주기에서의 합류](all_bases/notes/rivers/BlockEntrance.md)는 새 제곱합 부등식을 첫 회전에 적용한다. $P=b/\ell<2$이면 $b\ge2^{24}$에서, $P\le3.01$이면 $b\ge2^{25}$에서 해당 라벨의 모든 궤도가 합류한다. [다섯 구간의 검산](all_bases/notes/rivers/verify_block_entrance.py)에서 진입 조건의 좌변 상계는 최대 $0.906446$, 우변 하계는 $0.9328$이다. 주기가 더 짧은 라벨에 이 계산을 그대로 적용할 수는 없다.

[짧거나 중간인 주기에서의 합류](all_bases/notes/rivers/AlignedEntrance.md)는 $b\ge2^{25}$이고 $P\ge48$인 모든 라벨을 다룬다. $48\le P<512$에서는 위상을 맞춰 첫 회전을 추정한다. $P\ge512$에서는 첫 번째 푸리에 계수 하나에서 얻은 하한과 이진 단어의 빈도를 이용한다. [27개 직접 비교와 9개 위상 정렬 구간](all_bases/notes/rivers/verify_aligned_entrance.py)이 각각의 조화수 조건을 통과했다.

[중간 주기의 세 자릿수 비교](all_bases/notes/rivers/ThreeDigits.md)는 $2^{25}\le b<2^{26}$이고 $3\le P<48$인 경우를 다룬다. [첫 하강에 드는 시간](all_bases/notes/comparison/RotationAreas.md)을 두 부호의 면적에 반영해 두 번째 회전의 폭을 $0.0225$ 미만으로 줄였다. 위쪽 자릿수 세 개만 남겨도 충분해져 아래쪽에서 필요한 기울기 범위가 좁아진다. [정수 높이를 지날 때의 이득](all_bases/notes/comparison/SpatialFeedback.md)과 [기울기의 점프 전후를 직접 비교한 추정](all_bases/notes/comparison/JumpSpectrum.md)을 함께 썼다. [주파수 합산](all_bases/notes/comparison/verify_jump_spectrum.py)은 약수 326종을, [진입 조건](all_bases/notes/rivers/verify_three_digits.py)은 주기와 진법의 조합 44개를 검사한다. 진법마다 라벨을 열거할 필요가 없다.

**검산 정정.** 처음 공개한 주파수 합산 코드가 소수의 배수를 제외하는 조건을 반대로 적용했다. 이를 고쳐 [1,365개 조건 조합](all_bases/notes/comparison/jump_spectrum.c)을 직접 대조하고 326종을 다시 계산했다. $P$가 $[10,12),[12,16),[16,20),[40,48)$인 네 구간에서는 오차 상계를 각각 $54.1,53.7,53.9,53.3$으로 올렸다. 새 값으로도 합류 부등식 44개가 모두 성립한다.

[곱셈 잉여류의 제곱합](all_bases/notes/comparison/CosetEnergy.md)은 위상 분모 $m$의 소인수가 많을 때도 주파수 오차가 한꺼번에 커질 수 없음을 보인다. 큰 가우스 합이 가능한 주파수의 배수 조건을 반영하면 처음 $N$개 주파수의 에너지는 $Nm/\ell^2$ 이하다. 시간 주파수를 고정한 명제다. [수치 상계](all_bases/notes/comparison/verify_coset_energy.py)에서는 $b\ge2^{24}$, $P\le40$일 때 위상 평균의 오차를 $0.019597$ 이하로, 한 비용 구간의 보정 계수를 $1.274$ 미만으로 줄였다. 이 두 상계만으로 그 범위의 합류가 따라오지는 않는다.

[하한 $2^{24}$의 증명](all_bases/notes/rivers/UniformEntrance.md)은 주기 비율 $P=b/\ell$에 따라 세 가지 논증을 잇는다. $P<2$는 이전 [긴 주기 증명](all_bases/notes/rivers/BlockEntrance.md)을 쓴다. $2\le P<48$에서는 [기울기의 변화와 진동을 함께 추정](all_bases/notes/comparison/CoherentSpectrum.md)한다. 적분의 두 항을 합친 다음 절댓값을 취하고, 평균에서 벗어나는 부분은 제곱합으로 제어한다. [기울기와 간격을 덮는 정수 계산](all_bases/notes/comparison/CoherentGrid.md)은 승수 3개에 대해 각각 홀수 약수 416개를 검사한다. [첫 하강 이후 남은 시간](all_bases/notes/comparison/FirstDrop.md)을 써서 단위 이동의 속도 차이를 $1/3$ 이상으로 키웠고 [진입 조건 60개](all_bases/notes/rivers/verify_uniform_entrance.py)가 성립한다.

[$P\ge48$의 비교](all_bases/notes/rivers/MatchedRange.md)에서는 주기가 더 짧아질 때 [정수 점프 상계에 두 지수](all_bases/notes/comparison/TwoExponents.md)를 적용한다. 첫 회전 폭이 크면 그 폭에서, 작으면 이진 전개에서 1 직전의 0이 나타나는 빈도에서 필요한 여유를 얻는다. [시계 정렬 9개와 직접 비교 38개](all_bases/notes/rivers/verify_matched_range.py)로 이 범위를 덮는다.

[$b\ge2^{23}$에서 $\ell\le b/48$의 증명](all_bases/notes/rivers/CoupledRange.md)은 귀환의 최대 높이와 비용 구간의 아래 끝점을 함께 추정한다. [하강에 걸리는 시간을 역으로 적분](all_bases/notes/comparison/InverseSeams.md)하면 첫 회전의 전체 폭에 걸쳐 하강 속도가 $1/2$ 이하가 된다. 네 번째 폭에서 반올림 여유를 넘는 양이 $t$이면 아래 끝점의 하한에 $35t$가 추가된다. 시계를 맞춘 경우에는 세 번째 폭을 써서 $(52/3)t$를 얻는다. [이진 순환에서 일부 비트를 지운 뒤의 접두부](all_bases/notes/comparison/CyclicPrefix.md)를 이용하면 빠른 비교에서 첫 폭 전체를 쓸 수 있고, 위상 이동에 따른 차감도 $2.42/P+40/b$로 줄어든다. [직접 비교 16개와 시계 정렬 13개](all_bases/notes/rivers/verify_coupled_range.py)는 첫 폭을 따로 나누지 않고 통과한다.

[시간 구간의 양쪽 끝에서 창을 접는 방법](all_bases/notes/comparison/ReflectedWindows.md)으로 각 시간 블록을 같은 횟수만큼 합산한다. 움직이는 입력값을 고정값으로 바꾸는 비용의 주요항이 절반으로 줄어든다. 또 위상의 기약분모 $m_0$를 쓰면 푸리에 오차의 크기를 $\sqrt{m_0}/b$로 추정할 수 있다. 이 값이 $1/4096$ 이하일 때에는 기존 주파수 격자를 다시 쓸 수 있다. [143개 구간에서 진입 부등식](all_bases/notes/rivers/verify_reduced_denominators.py)을 검산했다.

[전체 하한을 $3\cdot2^{22}$로 내린 논증](all_bases/notes/rivers/ThreeQuarters.md)은 남은 주기 중 $P<40$에서 [평균의 도함수 오차를 다시 추정](all_bases/notes/comparison/PrimitiveSpectrum.md)하고 $40\le P<48$에서는 시계를 정렬한다. [회전 궤도별 가중치](all_bases/notes/rivers/OrbitWeights.md)는 한 단계 작은 거듭제곱에서 먼저 얻은 높이 상계를 이용해 늦은 출발의 비용을 한 단계에 한 칸으로 줄인다. 첫 교차에서 버리던 마지막 항을 남기면 조화수 부등식에 하한이 하나 더 생긴다. 이를 함께 사용해 $\lambda_0 U\le.973$까지 허용한다. [진입 조건 검산](all_bases/notes/rivers/verify_three_quarters.py)은 주파수 추정 72개와 시계 정렬 2개에 적용한다.

[$2^{23}$부터 두 주기 범위를 확대한 증명](all_bases/notes/rivers/OuterPeriods.md)에서 $P=b/\ell\le3$이면 두 배 순환이 기약분모의 전체 가역 잉여류를 채우거나 정확히 그 절반을 차지한다. [소수 부분 함수의 위와 아래를 감싸는 119차 삼각다항식](all_bases/notes/comparison/WeightedBand.md)을 쓰고, 같은 시간 주파수의 기여를 제곱합과 부분적분에 나누어 배정했다. [빠른 비교에서 양쪽 끝의 구간을 각각 묶는 방법](all_bases/notes/comparison/JoinedWindows.md)으로 오차를 $.0244$보다 작게 만들었다. $P\ge40$에서는 시계 정렬과 귀환 폭 추정을 사용한다. [24개 구간의 검산](all_bases/notes/rivers/verify_outer_periods.py)이 두 범위의 진입 조건을 확인한다.

[이전 전 주기 하한 $2^{23}$](all_bases/notes/rivers/AllPeriods23.md)은 시간 주파수 하나를 고정했을 때 공간 주파수를 두 배 순환별로 묶는 [제곱합 부등식](all_bases/notes/comparison/PhaseEnergy.md)을 쓴다. 한 순환의 항들은 푸리에 계수의 절댓값이 같고, 순환마다 허용되는 시간 주파수에 배수 조건이 있다. 순환 안에서 합한 뒤 순환 사이에서 제곱합을 취하면 한 진법의 모든 기약분모 $b-1$ 라벨을 동시에 다룰 수 있다. [정수 계산](all_bases/notes/comparison/PhaseGrid.md)은 $2^{23}\le b<3\cdot2^{22}$의 짝수 진법 가운데 $3<b/\ell<40$인 995,957개를 검사했다. 진법 6구간과 주기 비율 13구간을 교차한 [진입 조건 78개](all_bases/notes/comparison/verify_phase_energy.py)가 모두 성립했다. 개별 시작값이나 고정 이동량은 열거하지 않는다.

[주기 10 이하의 합류](all_bases/notes/rivers/ShortPeriodBand.md)는 모든 $b\ge2048$에서 성립하는 손증명 후보다. 위상별 귀환 중 가장 큰 매개변수를 택하고 한쪽에서만 시간 이동을 적용한다. [검산](all_bases/notes/rivers/verify_short_period_band.py)에서 224개 순환과 33개 진법 구간의 유효한 조합은 6,752개였다. $2048\le b<2^{26}$에서 각 순환의 기약분모가 $b-1$을 나누는 횟수를 합하면 168,328,781쌍이다. 주기가 긴 라벨은 이 계산에 포함하지 않았다.

[기존 궤도에 대한 양자택일](all_bases/notes/rivers/BroadRows.md#6-the-alternative-for-an-older-orbit)도 얻는다. 먼저 출발한 강이 위 대표점 중 하나라도 지나면 해당 대표와 합류한다. 모두 피한다면 첫 행부터 긴 연속 구간의 매 행에서 남은 좁은 부분을 실제로 방문해야 한다. 라벨의 주기가 $\ell$이면 대표점이 $\ell$개까지 남을 수 있고, 좁은 부분에 머무르는 궤도도 아직 배제하지 못했다. [정수 검산](all_bases/notes/rivers/verify_broad_rows.py)은 보수 좌표와 진법 공통 상수의 계산을 확인한다.

[출구 자릿수와 시각을 함께 자르는 방법](all_bases/notes/rivers/NestedCuts.md)은 대표점 목록을 $\ell(b^L+1)$개까지 허용하는 대신, 이를 모두 피한 **같은 한 궤도**에 대해 $L\le h^{1/4}/8$자리까지 중첩된 제한을 얻는다. 마지막 깊이의 첫 $j$자리만 남긴 수를 $A_j$라 하면 $s_b(A_j)$가 검사할 시각을 정한다. 시각과 깊이의 접두부를 함께 빼면 원래와 정확히 같은 비용의 점화식이 나온다. [6절](all_bases/notes/rivers/NestedCuts.md#6-reading-the-terminal-digits-one-unit-at-a-time)은 검사 시각의 깊이만으로 마지막 자릿값을 큰 것부터 한 단위씩 읽는 규칙을 준다. 대표점 수가 늘어나므로 이 결과로 합류류 수가 줄었다고 결론짓지는 않는다.

[첫 출구까지 깊이의 변화](all_bases/notes/rivers/RowProfile.md)는 진입점이 첫 행에 있는 경우를 다룬다. 한 행의 폭을 $P$, 행 개수를 $N$, 기준 비용을 $\lambda$라 하고 $\delta=\lceil b(\lambda+\rho)\rceil$로 정한다. 명시된 범위에서 첫 출구 시각은 $N-1$ 또는 $N$이다. 같은 행 배정을 유지하면 오른쪽 끝부터 센 깊이 $v_i$가 모든 시각에서

$$
 \left|v_i/P-\min\{v_N/P,\rho+i/N\}\right|\le\epsilon_b+5/b
$$

를 만족한다. 여기서 $\epsilon_b=\exp(-\sqrt{\log b}/10)$이다. 양 끝에서 떨어진 일정 구간은 오차 $P/b+o(P)$ 이내에서 진입 위치를 출구에 보존한다. 다른 구간은 0 근처로 모인다. 마지막 깊이를 사전에 결정하지는 않는다. [검산](all_bases/notes/rivers/verify_nested_cuts.py)은 유한한 경계 조건을 만족한 궤도와 그렇지 않은 궤도를 따로 센다.

이 점들은 행 $i$부터 정확히 $N-i$걸음 뒤에 첫 경계를 넘어 너비 $O_b(r)$ 안으로 들어간다. 다음 구간에서 도착 위상이 같은 점끼리 한 시각에 만난다. 따라서 서로 다른 행에서 온 두 점의 걸음 수 차이는 행 번호 차이다. 반면 왼쪽 폭을 $P$의 일정 비율로 늘리면 지정한 시각에 경계를 넘지 못하는 점들이 생긴다. 이들은 이후에도 유한 시간 동안 서로 떨어질 수 있다. [정수 모형](all_bases/notes/rivers/verify_linear_windows.py)은 작은 매개변수로 부호 점화식과 합류 시각을 확인한다. 모든 초기 궤도가 이 구간들을 지난다는 보장과 서로 다른 도착 위상 사이의 합류가 남아 있다.

### 하나의 이동량으로 거의 선형 크기의 구간을 합치기

[SingleDrift](all_bases/notes/rivers/SingleDrift.md)의 손증명은 모든 고정 진법에서 $2/3<\beta<1$을 택하고 $T=\lfloor\log_b J\rfloor$, $t=\lfloor T^\beta\rfloor$로 둘 때, $J$ 근처에서 이동량 $d$ 하나를 골라 $[0,b^{T-14t}]$ 안의 같은 위상을 같은 걸음 수에 합친다. $d$의 법 $b-1$ 나머지를 지정할 수 있다. 시작점이 $kd$에서 $b^{T-14t}$ 이내라면 $0\le k\le b^t$인 모든 $k$에 대해 처음부터 $k$걸음을 진행한 것으로 세어 같은 시각에 맞출 수 있다. 이때 비교하는 위상에도 각각의 걸음 수 차이를 반영한다.

먼저 [보폭에 따른 비교 상계](all_bases/notes/comparison/GrowingStride.md)로 큰 보폭에서도 부호 좌표가 범위를 벗어나지 않게 한다. 이동량에 넣은 자릿수들이 마지막 구간에서 원하는 시각에만 작용하도록 큰 올림 직전의 자릿수 합을 분해한다. $v=b^g W^K$일 때 낮은 자릿수에서 $v+jW-1$을 분해하려면 1을 $jW$ 쪽에서 빼야 한다. 이 계산으로 역순의 비용 $s_b(j-1)$이 나타나고 두 번의 짧은 압축과 마지막 합류를 같은 이동량 안에서 실행할 수 있다. [정수 검산](all_bases/notes/rivers/verify_single_drift.py)은 자릿수 공식과 이동을 따로 확인한다.

이 구간의 길이는 $J^{1-o(1)}$이지만 $J$에 대한 비율은 0으로 간다. 공통 대표 집합의 작은 원소들에 대한 제한과 지정한 걸음 수 차이로 합류하는 인접 구간의 폭은 개선된다. 일반 증명을 위해서는 남은 위치의 대표들이 이 구간 중 하나에 도착하도록 하거나, 다른 방식으로 합류시켜야 한다.

[나머지와 자릿수 합을 따로 맞추기](all_bases/notes/rivers/DelayedRemainder.md)에서는 마지막 시각을 정수로 만드는 나머지를 높은 자리에 두고, 그 수에 배수 하나를 더해 자릿수 합까지 지정한다. $T=\lfloor\log_b J\rfloor$일 때 초기 구간 오른쪽의 폭을 $J b^{-O_b((1+\log T)^{5500})}$ 이상으로 키웠다. 즉 잃는 자릿수가 임의의 고정된 $\epsilon>0$에 대하여 $o(T^\epsilon)$이다. 왼쪽에서 허용하는 오차는 $J b^{-O_b(\sqrt{T\log T})}$ 규모다. 지수 5500은 기존 구성을 적용하기 위해 넉넉히 잡은 값이라 실제 계산용으로는 매우 크다.

[상계가 처음 멀리 가는 차수](all_bases/notes/rivers/FirstExcursion.md)를 이용하면 왼쪽 범위의 손실을 줄일 수 있다. $P=b^r$이고 실제 이동량이 $PZ-(b-1)r+B$일 때, 상계가 처음 지정 높이에 도달하는 차수의 바로 앞에서 관찰한다. 양수 쪽이 아직 상한을 넘지 않는 동안, 한 자리 짧은 시계에 상계의 상승 부분을 옮겨서 음수 쪽 출발점도 0을 넘게 한다. 마지막에는 모든 행의 상대 위치가 음이 아닌 수가 된다. 한 번 더 기다리면 행 중심에서 $O_b(r)$ 이내로 모인다. 이 단계에서는 합류를 주장하지 않는다.

[행 양쪽의 합류](all_bases/notes/rivers/TwoSidedRows.md)는 이 첫 통과 뒤에 기존의 정밀 합류를 이어 붙인다. 모든 진법에서 하나의 이동량으로 각 행 양쪽에 같은 너비 $J b^{-O_b((1+\log\log J)^{5500})}$를 확보한다. 행 수는 $J b^{\Omega_b(\sqrt{\log_b J})}$ 이상이고 관찰 시간은 $J^{1+o(1)}$이다. 같은 트랙에서 행 번호로 보정한 위상이 같으면 정해진 시간에 만난다. 충분히 큰 진법에서는 실제 자리올림 하나로 서로 다른 트랙까지 합치는 공식도 얻었다. 임의의 앞선 궤도가 이 구간에 진입한다는 보장은 없다. [검산](all_bases/notes/rivers/verify_first_excursion.py)은 상승 구간의 복사, 부호 전환과 행별 걸음 수를 확인한다.

[모든 궤도가 동시에 격자에 가까운 구간](all_bases/notes/rivers/SparseRows.md)은 **모든 $b\ge2$**에서 성립하는 손증명 후보다. $P=b^h$, $k=\lfloor\sqrt{h/(b-1)}/10\rfloor$로 잡으면 어떤 실제 블록에서 그보다 앞선 모든 궤도에 공통으로 $P b^{2k}$개 연속 행을 고를 수 있다. 이 구간에서 궤도마다 하나의 $j$가 고정되고, $t$행의 위치는 원점 기준 $(t+1)P-1-jP/b^k$와 $6P/b^k$ 이내에서 일치한다. $s_b(j)=O_b(\log h)$다. 첫 자릿수들의 합이 크면 다음 격자 경계를 지나고, 행을 반복하기 전까지 그 경계에서 멀리 후퇴할 수 없다는 것이 핵심이다. 고정한 유한 개 궤도에는 여러 더 작은 행 크기도 동시에 쓸 수 있다. 서로 다른 중심의 위상과 이 구간 뒤의 실제 이동량은 아직 자유롭게 정할 수 없다. [검산](all_bases/notes/rivers/verify_sparse_rows.py)은 부호별 식, 교차 횟수와 행 크기 변환을 다룬다.

[같은 구간에서 격자를 거듭 좁히기](all_bases/notes/rivers/NestedRows.md)는 고정한 $0<\epsilon<1/2$에 대해 공통 구간 안에서 $m\asymp_{b,\epsilon}\sqrt h\,\log h/\log\log h$자리까지 정밀도를 높인다. 한 궤도의 중심을 나타내는 이 $m$자리의 합은 $h^\epsilon$ 이하다. 더 작은 구간에서 시간의 앞자리를 먼저 떼어 내면, 후퇴 상계에 드는 비용은 지금 단계의 자릿수 차이만으로 정해진다. 최종 오차 $P/b^m$는 귀환 추정에 드는 자릿수 손실보다 더 많은 자릿수를 절약하지만, 마지막 공통 구간의 길이도 짧아진다. [검산](all_bases/notes/rivers/verify_nested_rows.py)은 중첩 원점과 상위 경계 바로 아래에 도착하는 경우를 포함한다.

[마지막 행까지 넓히기](all_bases/notes/rivers/LateRows.md)에서는 상계의 시작 높이 자체를 올리고 가장 뒤의 접두부에 상승 구간을 복사한다. 덕분에 위 합류 정리의 허용 행 수가 첫 통과까지의 전체 행 수에서 고정된 비율을 차지한다. 양쪽에서 같은 폭을 보장하는 비율은 적어도 $1-1/b-o(1)$이다. 오른쪽에서는 마지막 행까지 허용하며, 왼쪽도 폭을 줄일수록 더 늦은 행까지 허용한다. [검산](all_bases/notes/rivers/verify_late_rows.py)은 복사된 접두부의 경계와 자릿수 합을 검사한다.

[경계를 넘어도 시계를 진행하는 점화식](all_bases/notes/rivers/AdvancingWraps.md)에서는 한 블록을 통과할 때 위상이 $M$칸만 진행해 같은 회전 궤도에 남는다. 두 기울기를 이용한 계산을 이 규칙에 맞추면 각 회전 궤도에서 예외 높이의 상밀도가 작다. 전체 라벨의 동시 결론에는 궤도 수에 따른 조건이 남는다.

[행 안의 작은 거듭제곱](all_bases/notes/rivers/InnerRows.md)은 충분히 큰 진법에서 $M=b^h$, $r=(M-1)/(b-1)+h+l$, $0\le l\le h/10$으로 둔다. $P=b^r$에서 이동량이 $P-(b-1)r-A$이고 $A$가 상계 임계값 미만인 임의의 고정 정수일 때, 행 중심에서의 변위 안에 크기 $M$인 작은 비교가 실제로 나타난다. 이 비교가 성공하는 높이에서는 오른쪽으로 행 길이의 일정 비율, 왼쪽으로 $P^{1-o(1)}$인 구간에서 행 번호로 보정한 위상에 따른 합류를 얻는다. 작은 높이 $h$에 대한 밀도 결과이며, 큰 지수 $r$은 특수한 수열이다. [검산](all_bases/notes/rivers/verify_inner_rows.py)은 첫 시계의 별도 보정, 연속된 경계 통과와 실제 강의 갱신을 비교한다.

[같은 이동량으로 더 많은 행을 포괄하기](all_bases/notes/rivers/LongPowerRows.md)에서는 위 작은 비교 앞에 첫 통과를 추가했다. 이동량은 고정한 채 오른쪽 구간의 너비를 $P$에 비례하게 유지하고 왼쪽에서는 $(\log_b^* r)/(b-1)+O_b(1)$자리만 잃는다. 행 수는 $P$보다 $b^{\Omega_b(\sqrt r)}$배 이상 많다. 진입 범위와 행 번호에 따른 위상 조건이 남으며 큰 지수의 선택은 위와 같다. [검산](all_bases/notes/rivers/verify_long_power_rows.py)은 첫 통과 전후의 두 좌표계와 합류 시계를 확인한다.

[관찰을 작은 칸 하나 앞당기기](all_bases/notes/rivers/ShortFastPulse.md)로 경계를 조금 일찍 지나는 경우까지 포함했다. [큰 음수 변위를 허용하는 점화식](all_bases/notes/rivers/WideWraps.md)은 두 가지 시계 규칙에서 모두 같은 밀도 상계를 준다. 따라서 [지수 구간의 확장](all_bases/notes/rivers/ExponentBands.md)에서는 위의 $l\le h/10$을 $l\le\delta_b b^h$로 늘릴 수 있다. 한 회전 궤도마다 큰 지수 $r$의 구간들이 양의 하로그밀도를 갖는다. 이 구간에서 상계 임계값보다 낮은 부호 있는 비교는 시작 시계가 달라도 정규화한 위상이 같으면 같은 끝값을 갖는다. 같은 구간에 초기 도달표의 목표 지정도 넣을 수 있다. 그 높이에서 모든 실제 궤도가 표를 지난다는 결론은 아직 없다. [검산](all_bases/notes/rivers/verify_wide_wraps.py)은 두 시계 규칙과 귀환 및 지수 조건을 확인한다.

[한 자리 배수에서 되감기](all_bases/notes/rivers/FastWraps.md)에서는 $M=b^h$에 대해 공간 경계를 $kM$으로 고르고 시계는 $M$만큼 진행한다. 긴 순환의 한 회전 궤도에서 마지막 높은 기록이 같으면 남은 시간 차이가 $8M/b$ 이하다. 따라서 실패한 높이마다 궤도 크기에 비례하는 서로 다른 기록이 필요하고, 그런 내부 높이 $h$의 상밀도는 $O(1/b)$다. 이 추정은 $0.76b\le k\le0.86b$에 동시에 적용된다.

[더 짧은 시계](all_bases/notes/rivers/ShortHorizons.md)에서 $Dr-Dh-k-kM\in[0,\delta_b M]$인 $r$을 택하면 앞선 낮은 구간에 더해 높은 시작값의 연속 구간도 첫 단위 속도 계수 $c$에서 성공한다. $P=b^r$, $Q=P/b$, $g$를 첫 속도 $b$ 계수로 쓰면 $(g-c+1)Q$부터 $(b-c+a_0-3)Q$까지는 같은 위상끼리 **시계 $Q$에서 이미 일치**한다. 마지막에 크게 미달하는 $c+1$ 경로에서 다음 기록도 높은 경우, 미달량이 $(c-a_0+3)Q$ 이상이면 별도의 빠른 통과가 강제된다. [검산](all_bases/notes/rivers/verify_fast_wraps.py)은 세 가지 입력 부호와 시계, 마지막 기록의 위상과 중복 횟수를 확인한다. 원래 궤도가 반드시 합류한다는 결론은 아직 남아 있다.

[양수에서 다시 시작하는 경우](all_bases/notes/rivers/PositiveWraps.md)에는 두 가지 폭을 사용한다. 큰 폭에서는 같은 위상끼리 만나고, 작은 폭에서는 한 단계 아래의 합류 구간으로 모두 보낼 수 있다. 두 폭에 대한 나쁜 높이의 상밀도는 한 회전 궤도당 $O(1/b)$다. 큰 폭에 쓸 수 있는 지수가 한 구간 안에서 차지하는 비율에 진법과 무관한 하한이 생겨, 이 두 조건을 서로 다른 크기에서 동시에 맞출 수 있다.

[두 높이의 결합](all_bases/notes/rivers/NestedHolds.md)은 실제 경로에 적용된다. 물리적으로 한 번 멈추면 음수 입력이 쓰는 시계가 한 칸 달라져 안쪽에서는 직전 회전 궤도를 써야 한다. 이를 보정하면 긴 순환에서 검토하는 $K$ 규모의 블록들 중 상수 개를 빼고는 멈춤이 $(q-2)Q$ 또는 $(q-1)Q$ 부근의 짧은 두 구간으로 제한된다. $G=o(b)$이면 빼는 블록도 없다.

[빠른 비교로의 환원](all_bases/notes/rivers/FastReduction.md)에서는 같은 높이에 마지막 표의 합류도 지정한다. 반례가 있다면 속도 $b$의 첫 계수에서 미달 기록이 없는 위상이 $\gg\min(\ell,K)$개 필요하다. 또 길이가 무한히 커지는 지정 구간마다 $b^{r-1}\equiv1\bmod u$인 모든 높이에서 빠른 기록의 손실 합이 $\gg b\min(\ell,K)/(1+\Delta)$여야 한다. 전체 차수에서의 상평균은 $4\ell$ 이하지만, 이 특정 구간에 집중되는 경우는 아직 배제하지 못했다. [검산](all_bases/notes/rivers/verify_positive_wraps.py)은 두 종류의 시계, 끝의 한 걸음과 위상 수를 확인한다.

[빠른 계수에서의 연속된 실패](all_bases/notes/rivers/FastPhases.md)는 위상 하나가 아니라 연속한 $\lfloor0.405b\rfloor$개를 쓴다. $G\le0.02K$일 때 반례가 있다면 모든 위상에서 속도 $b$의 첫 계수에 대해 무한히 큰 실패 시작값이 존재해야 한다. 특히 어느 위상에서든 안정된 미달 기록이 하나만 있어도 이 범위의 합류가 따른다. 두 가지 시간 창을 서로 섞어 골라도 성립하며 큰 소인수를 가정하지 않는다. $G$가 더 클 때도 $\gg\min(K,G)$개 연속 회전 궤도에서 같은 실패가 필요하다. [검산](all_bases/notes/rivers/verify_fast_phases.py)은 두 시간 창의 회전, 빠진 구간과 접두부를 확인한다.

[한 번 또는 세 번 넘는 경우](all_bases/notes/rivers/ThreeCrossings.md)를 나누면 빠른 계수의 부호 있는 비교에서도 마지막 구간을 조절할 수 있다. [성공 구간의 이동](all_bases/notes/rivers/FastTransfer.md)은 안쪽 위상별 끝값을 고정한 채 바깥 차수를 바꾸어 다음 시작값을 정확히 정수만큼 옮긴다. [모든 위상의 성공 구간](all_bases/notes/rivers/FullFastIntervals.md)은 이를 반복한다. 한 위상이라도 안정된 미달 또는 양의 선행 시간을 가진 도달 기록이 있으면 같은 회전 궤도의 모든 위상에 동시에 쓸 수 있는 구간을 얻는다. [검산](all_bases/notes/rivers/verify_three_crossings.py)은 계수, 마지막 자리올림, 평행이동과 회전 선택을 확인한다.

**[연속 차수에서의 손실](all_bases/notes/rivers/PersistentFastLoss.md)** 로 충분히 큰 진법에서는 $u\le10^{-10}b$이면 모든 고정 가산량에서 같은 라벨끼리 합류한다는 손증명 후보를 얻었다. 여기서 $\ell=Gu$는 순환 길이이고 $u$는 $\ell$에서 $b$와 공통인 소인수를 전부 제거한 수다. 실패가 처음으로 낮은 위치에 도달하기 직전의 값을 한 자리 아래의 같은 문제로 옮긴다. 그래서 목표를 지정한 높이 하나에서 시작해 연속된 차수마다 손실을 강제하고 전체 평균과 비교할 수 있다. 남는 반례 후보는 $u$가 $b$의 고정된 양의 비율 이상이고 $G$가 절대상수로 제한된 경우다. $10^{-10}$은 거친 합산에서 나온 값이고 적용 가능한 최초의 진법은 계산하지 않았다. [검산](all_bases/notes/rivers/verify_persistent_fast.py)은 작은 차수로의 이동과 구간 길이 계산을 확인한다.

**[충분히 큰 모든 홀수 진법](all_bases/notes/rivers/AdjacentDigits.md)** 에서는 모든 가산량에 대해 라벨이 같을 때 그리고 그때에만 합류한다는 손증명 후보다. 충분히 큰 짝수 진법에서도 남는 라벨은 많아야 하나다. 법 $b-1$에서 $1$의 두 배 순환이 $-1$을 포함해야 하고 그 순환에서만 문제가 남는다. 따라서 $b-1$이 법 $8$에서 $7$인 소인수를 갖거나 각각 $3$과 $5$인 소인수를 모두 가지면 이 경우도 없다.

핵심은 음의 안정 순환에서 $D/2$ 바로 아래와 위의 대표를 $l,r_+$라고 할 때 반례라면 $r_+=l+1$이어야 한다는 점이다. [두 칸의 하한](all_bases/notes/comparison/FastBarrier.md)은 첫 빠른 계수의 상한을 $l+2$로 내린다. [마지막 낮은 비트](all_bases/notes/comparison/LastLowBit.md)는 버지스의 문자합 추정과 마지막 두 자리올림을 이용해 어떤 태그에서는 $r_+$ 이하의 빠른 계수로 기한 내 도달이 불가능함을 보인다. [검산](all_bases/notes/comparison/verify_fast_barrier.py)은 점화식과 궤도 산술을 확인한다. 이 결과는 점근적인 손증명 후보이고 전체 진법이나 Lean 검증을 마친 결론은 아니다.

**[빠른 비교의 역방향 전이](all_bases/notes/rivers/ReverseFastTransfer.md)** 로 앞에서 남은 짝수 진법의 긴 순환도 포함한다. 빠른 계수 $g$가 속도 1에 필요한 계수보다 충분히 높으므로 큰 입력은 속도 $b$를 얻지 못해도 음수가 되지 않는다. 따라서 한 시점의 실패값을 더 큰 차수의 한 자리올림 직후에 정확히 지정할 수 있다. 만약 큰 쪽에서 성공하면 원래 경로도 다음 기록을 얻어야 하므로, 실패 하나가 더 큰 차수의 연속 구간 전체로 전파된다. 두 번째부터는 회전량을 지정할 수 있어, 성공 입력이 반드시 있는 위상과 모순된다. [검산](all_bases/notes/rivers/verify_reverse_fast.py)은 지정값, 시계 전환과 위상 순회를 검사한다.

[충분히 큰 모든 진법의 합류 판정](all_bases/notes/rivers/AllLargeBases.md)은 이 논증을 실제 경로로 돌려놓는다. 짧은 순환에 계수 합산을 쓰고, 긴 순환의 실패 경로가 반드시 위의 빠른 성공 궤도 중 하나를 지난다는 것을 이용한다. 앞서 얻은 문자합 추정과 홀수 진법 판정은 별도 경로로 남긴다. 여전히 모든 $b\ge2$의 판정을 위해서는 진법의 하한을 없애거나 그 아래를 다루는 공통 논증이 필요하다.

이 방법은 공차 $D$인 여러 이동량과 여러 행을 동시에 다룬다. 한 행의 폭을 $P$라 하고 이동량을 $PZ-C$라 쓰면, 행 번호가 법 $Z$에서 같고 출발 시각을 보정한 위상이 같은 점들은 정해진 시각에 합친다. 행 번호의 나머지나 이동량을 바꾸어도 마지막에 **각자의 원점을 뺀 값**을 비교할 수 있다. 서로 다른 원점을 뺀 결과가 같다는 사실만으로 실제 합류를 결론지을 수는 없다. [정수 검산](all_bases/notes/rivers/verify_delayed_remainder.py)은 같은 마지막 갱신식이 나오는지 확인한다.

### 다른 이동량에서 본 같은 구간

[구간 방문 정리](all_bases/notes/rivers/CrossingWindows.md)에서는 $T=\lfloor\log_b J\rfloor$, $t=\lfloor T^\beta\rfloor$로 두고 위의 이동량 $d$를 한 번 고른다. $kd$ 바로 왼쪽의 구간은 $k\le b^{T-15t}$까지 출발 시각 보정이 가능하다. $k$를 두 배 순환의 공통 주기의 배수로 잡으면 이 모든 구간에서 같은 나머지끼리 $T_d$로 한 점에 모인다.

한편 $[J/2,2J]$ 안의 다른 이동량 $d'$ 중 $J^{o(1)}$개 이하를 제외하면, 일정한 범위 안의 모든 시작점이 $T_{d'}$에서 이 구간들의 합집합을 목표 위상으로 방문한다. 방문 후 $d$로 바꾸면 합류가 보장되지만, 일반 추측에서는 이 변경을 허용하지 않는다. 대신 **원래 이동량을 고정한 채** 다음 검사를 얻는다. 반례가 있다면 미리 정한 구간 안에서, $d$에서는 합류하는 간격 $m$의 이웃쌍 중 $d'$에서는 큰 경계까지 갈라지는 쌍이 거의 모든 $d'$에서 반드시 나타난다. [정수 검산](all_bases/notes/rivers/verify_crossing_windows.py)은 구간 방문을 직접 대조한다.

### 실제 자리올림 한 번으로 이동량을 바꾸기

[실제 자리올림에 맞춘 합류](all_bases/notes/rivers/PhysicalSwitch.md)는 시작 위치 두 개를 미리 정했을 때 전환 시각을 따로 선택해야 하는 문제를 해결한다. 첫 구간의 이동량을 $A$, 다음 구간의 이동량을 $d$로 설계하고 큰 경계에서 자릿수 합이 실제로 그만큼 떨어지게 한다. 같은 위상의 두 진입점은 한 걸음의 크기에 맞먹는 거리에 있어도 합칠 수 있다. 큰 쪽이 한 걸음 먼저 경계를 넘는 경우, 작은 쪽은 경계 뒤의 $kd$ 부근에 도달하게 해 마지막 걸음 수 차이를 보정한다. 이때 원래 강의 $e$는 고정돼 있다.

[4–5절](all_bases/notes/rivers/PhysicalSwitch.md#4-allowing-genuine-variation-of-the-entrances)은 실제 진입 위치가 $A$에 따라 달라지는 경우를 다룬다. 반례가 있다면 정해진 매개변수 구간마다 두 강의 상대 위상이 바뀌거나, 진입 오프셋이 큰 폭으로 움직이거나, 위상이 맞지 않은 채 서로 매우 가까워지거나 양끝에 접근해야 한다. 미리 정한 오프셋을 합치는 정리를 실제 두 강에 바로 적용할 수 없는 이유가 이 의존성이다. [검산](all_bases/notes/rivers/verify_physical_switch.py)은 작은 정수 모형의 실제 합류와 큰 매개변수에서 반올림한 뒤의 경계 조건을 구분한다.

### 큰 눈금에서 보이는 궤도의 모양

[유한 전개 시각의 정리](all_bases/notes/comparison/GridTimes.md)는 실제 비교식 $x'=x+s_b(x)+a-s_b(u)$에서 시계 $u$가 고정된 보폭으로 늘어날 때를 다룬다. 시각과 상태를 모두 $P=b^h$로 나눠 얻은 극한 곡선을 $f$라 하자. 내부 시각 $t$가 유한한 $b$진 전개를 가지면 두 경우로 갈린다.

- $f(t)$도 유한 전개이면 좌우에서 높이의 변화량은 시간 차이의 상수배 이하다. 왼쪽에서 그 높이에 처음 도달했다면 해당 정수 시각에서 위쪽 오차는 $O(h)$이다.
- $f(t)$가 유한 전개를 갖지 않으면 왼쪽 평균 기울기는 0, 오른쪽 평균 기울기는 $+\infty$로 가야 한다. 이 경우가 실제로 나타난다는 주장은 아니다. [보폭에 가까운 회복 계수](all_bases/notes/comparison/FastStride.md)는 오른쪽 기울기의 하한을 준다.

따라서 평평한 구간의 높이도 유한 전개다. 고정된 개수의 실제 강을 이동량 $P-(b-1)h-a$에서 함께 진행하고 행 끝으로부터의 거리를 그리면, 모든 곡선을 동시에 일차식 또는 상수로 근사할 수 있는 공통 시간 구간을 고를 수 있다. 허용 오차와 궤도 개수 등을 고정하면 필요한 구간과 식의 목록은 유한하다. 목록을 실제로 구하는 알고리즘이나 정수 궤도끼리의 합류는 아직 얻지 못했다.

### 개별 궤도에서 강제할 수 있는 끝자리 패턴

[개별 궤도의 끝자리 정리](all_bases/notes/rivers/IndividualWords.md)는 시작점을 임의로 고정해도 성립한다. 길이 $l$의 끝자리를 읽어 얻는 법 $b^l$의 나머지를 원하는 순서로 유한하게 나열하면, 모든 허용 궤도가 그 순서를 무한히 많이 지난다. 관찰을 시작할 걸음 번호까지 고정된 등차수열로 제한할 수 있다. $H=2+e+(b-1)\lceil\log_b(M+2)\rceil$로 두면, 충분히 큰 $M$마다 $M$ 이하에서 출발한 모든 궤도가 $M$과 $M+H^C$ 사이에서 패턴을 만난다. 상수 $C$는 진법과 패턴의 크기, 등차수열의 공차에 의존한다. 빈도가 균등하다는 주장은 아니다.

핵심은 여러 구간의 이동량을 정할 때 실제 진입점 하나를 추측할 필요가 없다는 점이다. 진입 위치와 걸음 번호의 나머지를 모두 목록에 넣는다. 각 구간에서 남은 목록 중 일정 비율이 성공하도록 이동량을 고른다. 마지막에 접두부를 역순으로 구성하면 이 모든 선택이 하나의 고정된 강에서 실현된다. 이 방법으로 특정 궤도의 각 위상에서, 반경을 미리 정한 이웃 전체가 같은 위상끼리 같은 걸음 수에 합류하는 지점을 반복해서 얻는다.

[최소 이동량 차이](all_bases/notes/rivers/MinimalShift.md)는 위상을 보존하는 최소 양의 차이 $m$을 다룬다. 같은 라벨이 두 합류류로 갈라진다면 충분히 큰 $M$마다 위와 같은 구간에 $x$와 $T_e(x)+m$이 합류하지 않는 사례가 필요하다. 그러한 사례가 없다면 색이 바뀌는 간격 $m$의 이웃쌍을 거슬러 가며 $T_{e+m}$의 궤도를 얻는다. 그 궤도는 끝자리 $b-1$을 피해야 하므로 모순이다.

[여러 궤도 관찰 후의 분포](all_bases/notes/rivers/JointDigits.md)는 이동량을 바꾸는 보조 실험에서 여러 궤도의 이전 끝자리를 보았을 때, 그중 한 궤도의 더 나중 끝자리가 어떤 분포를 갖는지 다룬다. [갈라지는 방향의 판정](all_bases/notes/rivers/EdgeChoices.md)은 이를 이용해 $D=b-1$ 간격으로 다음 검사를 준다. 안정된 위상 $2^\alpha\mid x+e$에서 $b\mid x$이면 $y=T_e(x)$와 $T_e(x+D)=y+2D$ 사이에 두 쌍이 있다. 반례가 있다면 임의로 정한 유한한 관찰 범위에서, 끝자리와 이후 이동 거리 기록이 완전히 같은데도 한쪽에서는 $(y,y+D)$가, 다른 쪽에서는 $(y+D,y+2D)$가 합류하지 않아야 한다. 한 위치에서 두 쌍이 모두 실패하는 경우도 포함한다. 따라서 관찰 기록으로 두 쌍 중 하나를 고르는 어떤 규칙이든, 각 라벨에서 무한히 많은 구간에 걸쳐 선택한 쌍들이 모두 합류함을 보이면 충분하다. 그러한 합류 증명은 아직 남아 있다.

### 모든 정수 나머지로 관찰한 한 강

[임의의 법에서의 패턴 정리](all_bases/notes/rivers/ModularWords.md)는 끝자리의 법 $b^l$을 임의의 양의 정수 $N$으로 바꾼다. $g=\gcd(N,b-1)$로 두자. 한 궤도에서 $i$번째 항부터 관찰할 나머지 목록이 임의로 늦게 나타날 필요충분조건은 어떤 충분히 큰 $i$에서 각 나머지가 $2^{i+j}(x+e)-e$와 법 $g$에서 일치하는 것이다. 시작 인덱스를 등차수열로 제한할 때도 같은 판정이 적용된다. $N$이 $b-1$과 서로소이면 모든 유한 목록이 나타난다.

따라서 같은 라벨의 두 강은 어떤 법과 어떤 길이를 택해도 임의로 늦게 관측할 수 있는 나머지 목록의 집합이 같다. 반대로 법 $m$의 한 항만으로 다른 라벨은 구별된다. 각 관측을 실현하는 걸음 수가 법에 따라 달라질 수 있으므로, 합류에 필요한 정수의 일치까지는 아직 남아 있다.

한 항만 관찰하면 법을 키울 수도 있다. $h=\lfloor\log_b M\rfloor$일 때 $M$ 이하에서 시작한 각각의 강은 $M$에서 $M+M^{1-1/(128b)}$ 사이에서 $b-1$과 서로소인 $h/(1+\log h)^{p+3}$ 이하의 모든 법에서 모든 나머지를 지난다. 여기서 $p$는 진법에만 의존한다. 이로부터 주어진 궤도 위에 있는 점과 한 걸음에 합류하는 이웃의 간격을 $(1-o(1))(b-1)\log_b h$ 규모까지 미리 지정할 수 있다. [수치 예시](all_bases/notes/rivers/verify_modular_words.py)는 접두부의 나머지, 한 걸음 항등식 및 유한 관찰 범위에서 확인되지 않은 목록을 따로 기록한다.

### 여러 궤도가 함께 지나가는 안정된 구간

[여러 궤도 주변의 합류](all_bases/notes/rivers/OrbitNeighborhoods.md)는 원하는 유한 개의 실제 궤도를 먼저 지정한다. 각각의 강이 **같은 구간**에 처음 들어왔을 때부터 일정 횟수 동안 작은 오차를 주더라도, 마지막 위상에 따라 각 강 주변의 점들이 다시 합쳐지도록 할 수 있다. 위치가 커질수록 허용되는 오차와 연속 관찰 시간도 함께 커진다. 궤도마다 그 주변에서 합쳐진다는 뜻이며, 서로 다른 궤도들의 끝값까지 같다는 뜻은 아니다.

특히 합류하지 않는 두 궤도가 있다면, 하나의 궤도 위에 있는 각 위상의 점에서 다른 궤도에 있는 같은 위상의 가장 가까운 점까지의 거리는 무한히 자주 $(\log\log x)^\eta\log\log\log x$의 상수배 이상이어야 한다. 여기서 $x$는 방문 위치이고 $\eta>0$은 진법에만 의존한다. 따라서 반례가 존재할 경우 영원히 나란히 갈 수 있는 거리의 범위가 제한된다.

[공통 경계에서의 거리 하한](all_bases/notes/rivers/CommonSpacing.md)은 더 넓은 탐색 구간에서 하한을 높인다. $h=\lfloor\log_b M\rfloor$로 두면 $M$과 $M+M^{1-1/(128b)}$ 사이의 한 경계를 골라 $M$ 이하에서 시작한 모든 강에 동시에 적용할 수 있다. 합류하지 않는 두 강에 대해, 이 경계를 처음 넘은 뒤 첫 번째 강의 연속된 여러 방문점에서 두 번째 강의 같은 위상인 모든 방문점까지의 거리가 $(b-1-o(1))\log_b h$ 이상이다. 그래서 한 위상에서라도 가장 가까운 거리와 $\log_b\log_b x$의 비의 상극한이 $b-1$보다 작으면 두 강은 합류한다. [작은 정수 검사](all_bases/notes/rivers/verify_common_spacing.py)는 모든 후보가 제거되는 경우와 유한한 선택지만으로는 후보가 남는 경우를 나누어 계산한다.

### 상대거리 상한과 작은 보폭의 경계

[보폭에 대한 상대거리](all_bases/notes/rivers/RelativeSpacing.md)는 두 시각의 거리를 그 자리에서 한 걸음 진행하는 크기로 나눈다. $P\asymp_b\log M$인 큰 경계 근처에서, $M$ 이하에서 출발한 임의의 두 궤도가 $P^{1/3}$걸음 동안 상대거리 $P^{-1/3}(\log P)^{O_b(1)}$ 이내로 나란히 갈 수 있다. 두 궤도의 위상까지 같다는 결론은 이대로는 나오지 않는다.

같은 라벨의 주기를 $\ell$이라 하면, 해당 라벨의 시작점들을 $\ell$개 이하로 묶어 **한 그룹 안의 모든 쌍**에는 같은 위상으로 위의 상한을 적용할 수 있다. 그룹은 규모에 따라 달라질 수 있고 가까워지는 위치도 쌍마다 다를 수 있다. 동시에 여러 궤도를 모으는 더 약한 상한과, 서로 다른 위상이 장애로 남는 조건도 같은 노트에 있다. 상대거리의 수렴만으로 실제 정수 거리가 0에 도달하는 것은 아니다.

[같은 방문점에서 두 거리의 비교](all_bases/notes/rivers/MatchedSpacing.md)는 위상 수 $\ell$보다 많은 합류류가 한 라벨에 있는 경우를 다룬다. 이때 고정된 두 강을 골라 모든 위상에서 무한히 자주, 한 강의 방문점 $z$에서 다른 강의 같은 위상 최근접거리 $r$와 보폭 $L=s_b(z)+e$가

$$
 (b-1-o(1))\log_b L \le r \le L(\log_b z)^{-1/3+o(1)}
$$

을 동시에 만족하게 할 수 있다. 큰 간격을 맞출 때 반올림 목표에 작은 양의 차이를 남기고, 작은 간격은 실제 올림 전후 중 알맞은 쪽에서 비교한다. [정수 검산](all_bases/notes/rivers/verify_matched_spacing.py)은 세 경우를 분리해 확인한다. 두 부등식은 아직 양립한다. 이를 배제해도 합류류 수가 $\ell$ 이하로 줄어드는 데 그치므로 마지막에는 서로 다른 위상으로 갈린 경우도 처리해야 한다.

[작은 보폭의 공통 경계](all_bases/notes/rivers/LowSpacing.md)는 $j=\log_b^* M$으로 놓을 때 보폭이 $j+o(j)$인 구간을 만든다. 같은 위상 최근접거리의 상한은 $(\ell/2+o(1))j$이고, 끝까지 합류하지 않는다면 **같은 방문점**에서 하한은 $(b-1-o(1))\log_b j$이다. 이 두 차수 사이의 차이는 아직 남는다. 특히 앞의 큰 보폭 경계에서 얻은 하한을 이곳의 상한과 곧바로 비교할 수 없다. [거리 검산](all_bases/notes/rivers/verify_spacing.py)은 동시근사와 경계 양쪽의 계산을 따로 확인한다.

### 실제로 다른 색을 잇는 이웃과 큰 자리올림

[색이 실제로 다른 부모 이웃쌍](all_bases/notes/rivers/ActiveEdges.md)에서는 두 색만 쓰고 부모의 두 끝점 색이 다를 때만 추적한다. 올림이 없으면 정확히 한쪽 자식만 색이 바뀐다. 이 조건을 넣으면 반례가 있을 때 서로 다른 두 부모가 같은 관찰 정보에서 반대쪽 자식을 골라야 하거나, 큰 자리올림으로 순서가 뒤집힌 경우에 한정된 후보 목록과 유한 관찰 정보로는 바뀌는 자식을 정할 수 없어야 한다. 어느 쪽이 반드시 발생하는지까지는 모른다.

[큰 자리올림에서의 합류](all_bases/notes/rivers/HighCarryMeetings.md)는 특정한 높이와 국소 이동량에서 그 경계에 걸친 모든 간격 $D$의 이웃쌍을 실제로 합친다. 하나의 국소 이동량이 여러 경계 높이를 처리하며, 경계에서 $Dp$의 정수배만큼 떨어진 고정 반경의 이웃까지 포함한다. 여기서 $p$는 이동량의 자릿수 규모다. 계수의 자릿수 합이 제한된 무한한 지수족도 동시에 다룬다. 임의로 정한 과거의 두 강이 이 이웃들에 들어온다는 보장은 없다. [정수 검산](all_bases/notes/rivers/verify_active_carries.py)은 거듭제곱의 희소 표현으로 실제 갱신을 대조한다.

[두 번의 올림을 이용한 네 걸음 합류](all_bases/notes/rivers/DoubleFold.md)는 경계 하나와 그 양옆의 한 쌍을 먼저 정할 수 있다. $b\ge3$이고 경계와 이동량이 $O(b^p)$일 때, $k\ge 12p/25$자리의 올림이 생기는 간격 $D$의 쌍을 잡는다. 충분히 큰 $p$에서 길이가 $b^{\lfloor19k/20\rfloor}$인 **어느 이동량 구간에서든** 원하는 나머지로 네 걸음 안에 합치는 이동량을 고를 수 있다. 높이가 약 $k/2$인 올림을 두 번 이용하면 남은 간격은 $0,D,2D$ 중 하나다. 이때 높은 자리의 자릿수 합 하나는 두 번째 올림의 위치를 맞추고, 다른 하나는 마지막 합류를 정한다. [검산](all_bases/notes/rivers/verify_double_fold.py)은 큰 정수에서 원래 점화식을 직접 네 번 돌린다.

[현재까지의 정보로 선택하는 규칙](all_bases/notes/rivers/CausalEdges.md)은 다음 점의 보폭을 미리 보지 않는 경우에 큰 올림의 후보 수 제한을 없앤다. 시작 위치를 $M$, $H\asymp_b\log M$으로 놓자. 한 라벨이 두 색으로 갈린다면, 앞쪽의 $b^{H^{1-o(1)}}$개 연속된 정수에서 보폭을 전부 알고 현재 이웃쌍의 두 보폭까지 알더라도, 색이 다른 부모들에서 항상 색이 다른 자식을 고르는 규칙은 없다. 반례에서는 같은 관찰값을 가진 부모들의 가능한 자식 번호에 공통 원소가 없어야 한다. 이 결론은 앞의 유한 후보 정리보다 넓은 $M^{o(1)}$ 구간을 쓰며, 여러 걸음 앞을 보는 규칙까지 배제하지는 않는다.

[앞으로 여러 걸음의 정보까지 허용](all_bases/notes/rivers/FutureEdges.md)하면 선택이 달라질 수 있는 위치에 오기 전에 멈춰야 한다. 이때 선택한 자식 대신 부모 양 끝점의 실제 궤도를 계산한다. $h=\log_b H$일 때 앞의 관찰에 $\lfloor h/(2(\log h)^2)\rfloor$걸음까지의 보폭을 추가해도, 임의의 자식 번호를 쓸 수 있는 규칙에는 여전히 같은 충돌이 생긴다. 경계 직전의 보폭 상한을 조절해 매우 큰 올림을 한 번으로 제한한다. 그 올림이 일찍 나타나면 바로 다음에 더 작은 올림을 유도하고, 마지막에 나타나면 네 걸음 합류를 쓴다. 이 조절에서 벗어나는 접두부는 전부 세어 비용에 포함한다. [검산](all_bases/notes/rivers/verify_future_edges.py)은 보통 높이와 예외적인 접두부, 두 끝점의 진입 시각이 갈리는 경우를 나누어 확인한다. 실제 합류류가 이런 국소 정보로 항상 추적된다는 근거는 아직 없다.

### 끝자리로 이동량을 고르는 방법과 두 이동량의 공통 불변량

[유한 상태를 이용한 끝자리 제어](all_bases/notes/rivers/FeedbackWords.md)에서는 허용된 기계가 현재 상태와 아래 몇 자리만 보고 매번 음이 아닌 보정량을 고른다. 각 상태마다 외부에서 어떤 유한 단어를 입력하면 기계가 멈춘다고 하자. 이때 기계가 강의 실제 끝자리를 읽고, 기계의 선택이 다음 강의 위치에 반영되더라도 반드시 멈춘다.

[양쪽 끝의 색이 같은 구간](all_bases/notes/rivers/Brackets.md)에서는 이 결과로, 두 이동량이 모두 색을 보존할 때 한 구간의 양쪽 끝과 가운데의 색이 다른 상태를 추적한다. 이동량 차이가 $2m$일 때와 $(b-1)$의 작은 배수일 때는 구간 길이를 고정하고도 추적할 수 있다. [명시적인 비교 상수](all_bases/notes/comparison/ShortMargins.md)를 사용하면 이 경우와 큰 차이를 다루는 논증의 범위가 겹친다.

[두 자리 통과 증명](all_bases/notes/comparison/TwoDigitPassage.md)은 **모든 $b\ge64$**에 적용되는 손증명 후보다. $C=\lfloor7b/16\rfloor$로 두면 $x'=x+s_b(x)+C-s_b(t)$는 초기 시계가 $0$에서 $C-1-\lceil b/4+1\rceil$ 사이일 때 모든 비음수 입력에서 출발해, $j b^h$를 그 시계까지 통과한다. 비음수 가산을 임의로 허용해도 된다. 앞부분에서의 증가와 뒷부분에서 손실이 연속할 수 없다는 성질을 같은 두 자리 식으로 처리한다. 비영 라벨의 정확한 비교에서는 $a\le C$일 때 다항식 크기의 입력이 큰 거듭제곱을 마감 시계와 정확히 같은 시각에 처음 밟는 경우도 배제한다. 실제 강의 합류를 위해서는 여기에 진입 조건과 통과 시각의 상계를 더해야 한다. [검산](all_bases/notes/comparison/verify_two_digit_passage.py)은 두 방향의 좌표, 임의 가산, 부등식과 높은 자리올림을 다룬다.

[계수 $\lceil b/3\rceil$에서의 통과](all_bases/notes/comparison/ThirdPassage.md)는 **모든 $b\ge11$**로 범위를 넓힌다. 초기 시계가 $0$부터 $\max(1,\lfloor b/12\rfloor-2)$까지이면 모든 비음수 입력에서 출발해 간단한 목표 $j b^h$를 마감까지 통과한다. 같은 계수 이하에서 비영 라벨의 정확한 마감 적중도 배제한다. $b\ge1024$에는 세 걸음의 순손실이 하나 이하인 구간을 써서 손으로 증명한다. $11\le b<1024$에는 [한 가지 정수 검사](all_bases/notes/comparison/verify_third_passage.py)로 두세 자리 상하계를 확인하고 높은 자리올림은 공통 논증으로 처리한다. 이 검사는 개별 라벨이나 합류 여부를 열거하지 않는다. 통과가 지나치게 일찍 일어나는 경우와 실제 궤도의 진입은 여전히 별개다.

[반대쪽 부등식](all_bases/notes/comparison/UpperDigit.md)은 모든 $b\ge11$에서 계수가 $-\lceil3b/8\rceil$ 이하인 증가 시계 비교의 최대 높이를 입력 상한의 상수배로 제어한다. $b\ge4096$에는 자릿수 하나의 전진 속도를 구간별로 세고, 나머지에는 [공통 정수 검사](all_bases/notes/comparison/verify_upper_digit.py)로 한두 자리의 주기적 상계를 확인했다. 따라서 순환에 관계없이 $1-\lceil3b/8\rceil\le a_0\le a_*\le\lceil b/3\rceil$이다.

[두 이동량에 대한 분리 정리](all_bases/notes/rivers/TwoDriftSeparation.md)의 결론은 모든 $b$에서 $p$가 $D=b-1$의 양의 배수이면 $T_e$와 $T_{e+p}$에 공통으로 보존되는 값이 각 라벨에서 일정하다는 것이다. 반례의 지시함수에 적용하면 길이 $h$인 접두부가 만드는 서로 다른 색 분할은 적어도 $h$의 상수배이고, 자릿수 행렬의 랭크는 모든 체에서 $\log_2 h-O_b(1)$ 이상이어야 한다. [정수 검산](all_bases/notes/rivers/verify_brackets.py)은 끝자리 제어와 큰 이동량 차이에서의 걸음 수 조정을 확인한다. 일반 추측의 합류류는 한 이동량에 대해서만 보존되므로 두 번째 보존 조건은 별도로 확보해야 한다.

### 합류류의 개수와 걸리는 시간

$R_b(e;X)$는 $X$ 이하의 허용 시작점이 대표하는 합류류 수다. [경계 초과량](all_bases/notes/rivers/SparseBoundary.md), [희소한 시각의 기록](all_bases/notes/rivers/SparseClocks.md), [균일 추정 §5](all_bases/notes/rivers/UniformWindows.md)를 차례로 적용하면

$$
H_X=1+\log(2+e+\log_b^*X),\qquad
\Lambda(u)=(1+\log(1+\log(1+u)))^{1/14},
$$
$$
R_b(e;X)\ll_b\frac{H_X^{57D}\log(2+H_X)}{\Lambda(H_X)}.
$$

여기서 $\log_b^*$는 반복 로그다. 고정된 $e$에서는 모든 $\epsilon>0$에 대해 $R_b(e;X)=o((\log_b^*X)^\epsilon)$이지만, 전체 합류류 수가 유한한지는 아직 모른다.

[진법에 비해 작은 지수](all_bases/notes/rivers/SublinearExponent.md)는 위의 상계를 큰 진법에서 개선한다. 모든 $\epsilon>0$에 대해 충분히 큰 모든 $b$에서 $R_b(e;X)\ll_{b,\epsilon} H_X^{\epsilon b}$이다. 물리적 라벨별로 부호를 바꾼 비교 순환을 쓰고, 통과 비용과 유계 비용을 가깝게 고르면 기록해야 할 시각 수가 줄어든다. 여기서 작아지는 것은 **지수와 진법의 비율**이다. 고정된 진법에서 $X$를 무한히 늘릴 때의 유한성은 나오지 않는다.

[공간 접두부를 쓰는 압축](all_bases/notes/comparison/SpatialCompression.md)은 임의의 고정 계수에서 초기 높이가 $O(b^n)$이고 시작 시각이 유계이면, 시계 $b^n$까지 남은 서로 다른 위치 수가 $n$의 다항식 이하임을 보인다. 시작 높이의 자릿수 합이 충분히 커지는 첫 접두부에서 구간을 자르면 그 접두부의 비용만큼 오른쪽 경계를 통과하기 쉬워진다.

[실제 합류류 수에 대한 적용](all_bases/notes/comparison/EntryExponent.md)에서는 $a_0$를 해당 순환의 상계 임계값, $a$를 거의 모든 진입점의 통과가 보장되는 계수로 두면 $H_X$의 지수가 $a-a_0$이고 여기에 $\log H_X$의 다항식이 곱해진다. 이 단계에서는 $a_0$에서 정확한 식의 통과를 가정하지 않는다. 따라서 **모든 $b\ge3$에서는 $57D-1$, $b\ge11$에서는 $4D-1$**로 지수를 낮춘다. 충분히 큰 진법에서는 5절의 $\eta_b$를 써서 지수 $2b\eta_b+1$을 얻는다. [정수 예제](all_bases/notes/comparison/verify_spatial_compression.py)는 작은 범위의 접두부 계산을 확인하며, 계수가 충분히 크지 않아 해당 경로를 쓸 수 없는 입력은 따로 센다.

[아주 이른 통과를 먼저 줄이는 방법](all_bases/notes/rivers/EarlyFilter.md)은 같은 크기의 이동량을 여러 번 선택한다. 경계에 가까운 입력이 많을 때에는 [여러 행의 합류 구간](all_bases/notes/rivers/DelayedRemainder.md)을 써서 후보 수를 엄밀히 줄인다. 나머지는 첫 통과가 늦으므로 시계의 자릿수 합 중 한 단위를 상위 몇 자리에 반드시 써야 한다. 그 결과 통과가 보장되는 계수 $a$와 상계 임계값 $a_0$에서 $H_X$의 지수는 $\max(0,a-a_0-1)$까지 내려간다. 계수 $a$에서 요구하는 시작 조건은 해당 노트 1절에 있다.

[첫 큰 상승을 세는 방법](all_bases/notes/rivers/FirstExcursionCount.md)은 상계 대신 정확한 궤도에서 선형 상계가 처음 깨지는 계수의 최솟값 $c$를 사용한다. 처음 $h^8$에 닿기 전에는 매 시계 구간 끝에 깊이가 $O_b(h)$로 돌아온다. 가장 많은 접두부가 생기는 자릿수 합 $a-c$에서는 이 작은 높이에서 임계 궤도의 수를 직접 셀 수 있다. 모든 $b\ge11$에서 두 유한 비교 검사를 써서 합류류 수 상계의 $H_X$ 지수를 $4(b-1)-2$에서 $\lceil b/3\rceil+\lceil3b/8\rceil-2$로 낮춘다. 로그 인자는 식 (3)에 명시했다. $X$에 무관한 유한성은 이 상계만으로 나오지 않는다.

따라서 $(1+\log H_X)$의 고정 다항식 인자를 따로 두면 **임계 통과 가정 없이** $b\ge3$에서 지수 $57D-2$, $b\ge11$에서 $4D-2$, 충분히 큰 진법에서 $2b\eta_b$를 얻는다. 특히 $a_0+1$이 통과 조건을 만족하는 경우에는 그 다항식 인자만 남는다. [검산](all_bases/notes/rivers/verify_early_filter.py)은 제한된 접두부 수와 이동량을 바꾸는 실제 접합 공식을 확인한다.

[속도 $b$의 통과](all_bases/notes/comparison/SpeedB.md)는 $b\ge3$에서 계수 $\lceil b/2\rceil+8$만으로 선두 한 자리인 큰 목표 $S$를 시각 $S/b+1$까지 넘긴다. 충분히 큰 진법의 안정된 비영 위상에서는 계수가 $b-\delta$이고 $-b/3\le\delta\le b/5+O(1)$이면 마감 시각을 정확히 $S/b$로 당길 수 있다. 마지막 몇 자리에서 두 배 순환의 이진 전개에 10이 나타날 때마다 높이의 정수 하한이 하나씩 올라간다. [검산](all_bases/notes/comparison/verify_speed_b.py)은 올림 전후의 식과 마지막 정수 증가를 확인한다.

앞의 합류류 수 추정에 결합하면, 모든 $b\ge3$에 공통으로 $(1+\log H_X)$의 고정 다항식을 제외한 지수가 **$b+9$ 이하**다. 충분히 큰 진법에서는 앞서 구한 $2b\eta_b$ 상계도 함께 적용할 수 있다.

[시각차 지정](all_bases/notes/rivers/PrescribedLag.md)은 고정된 양의 간격 $g$와 걸음 수 차이 $r$에 대해 $T_e^i(x)=T_e^{i+r}(x+g)$인 시작점이 존재할 조건을 $\gcd(2^r-1,m)\mid g$로 판정한다. 조건이 맞으면 [빠른 합류의 개수](all_bases/notes/rivers/FastMeetings.md)는 $i=1$일 때도 $X^{\beta+o(1)}$이다. $1\le i\le N$과 $N\log\log X=o(\log X)$에서도 지수는 같고 $\sum_{j=0}^D b^{-\beta(1+rj/D)}=1$이다. 시작 위치를 선택하는 결과이므로 미리 정한 두 궤도에 곧바로 적용할 수는 없다.

반대로 [소요 시간 하한](all_bases/notes/rivers/ExitTimeScale.md)은 길이 $\ell$인 한 순환에서 $d$ 미만의 모든 해당 시작점이 공통점에 이르려면 적어도 $(2\ell/D-o(1))d/\log_b d$걸음이 필요함을 보인다. [빠른 합류의 필요조건](all_bases/notes/rivers/FastScale.md)에 따르면 이 시간 규모에서 가능하려면 $d$의 유계 배수에 최댓값 숫자가 길게 연속되어야 한다.

## 4. 개별 진법에서 전역 증명까지

이 절의 최종 결론은 모두 Lean에서 증명했다. ‘대표’는 공통 경계에 도달하는 궤도를 추적하기 위해 증명에서 고른 점이다. 한 대표를 임의의 작은 같은 위상 시작점으로 바꾸려면 별도의 합류 논증이 필요하다.

| 진법 | 법 $m$에서의 순환 | 합류류 수와 근거 |
|---|---|---|
| 2, 3, 5, 9 | $(0)$ | [1개](all_bases/lean/Classification.lean) |
| 4 | $(0),(1,2)$ | [2개](base04/papers/BaseFour.tex) · [원고 04](all_bases/papers/DigitalRiversInBasesFourSixSevenEight/DigitalRiversInBasesFourSixSevenEight.tex) |
| 6 | $(0),(1,2,4,3)$ | [2개](all_bases/lean/Classification/Six/Complete.lean) · [원고 04](all_bases/papers/DigitalRiversInBasesFourSixSevenEight/DigitalRiversInBasesFourSixSevenEight.tex) |
| 7 | $(0),(1,2)$ | [2개](all_bases/lean/Classification/Seven/Complete.lean) · [원고 04](all_bases/papers/DigitalRiversInBasesFourSixSevenEight/DigitalRiversInBasesFourSixSevenEight.tex) |
| 8 | $(0),(1,2,4),(3,6,5)$ | [3개](all_bases/lean/Classification/OctalComplete.lean) · [원고 04](all_bases/papers/DigitalRiversInBasesFourSixSevenEight/DigitalRiversInBasesFourSixSevenEight.tex) |
| 10 | $(0),(3,6),(1,2,4,8,7,5)$ | [3개](all_bases/lean/Classification/Decimal/Complete.lean) · [원고](base10/papers/BaseTen.tex) |

### 공통 출발점과 4진법

[첫 원고](all_bases/papers/DigitalRiversInArbitraryBases/DigitalRiversInArbitraryBases.tex)에서 이동량과 접두부를 이용하는 방법을 정리했다. [두 번째 원고](all_bases/papers/BeyondTernaryRivers/BeyondTernaryRivers.tex)는 역방향 비교와 초기 4·5진법 논증을 담는다. [3진법](base03/README.md), [5진법](base05/lean/HANDOFF.md), [9진법](base09/README.md)의 개별 논증은 결국 [거듭제곱 계열](power_family/papers/DigitalRiversOneAboveAPowerOfTwo.tex)과 함께 $m=1$인 경우의 통합 증명으로 이어졌다. [4진법](base04/README.md)에서는 비영 순환의 두 위상을 합쳐 $3\mid x+e$ 여부로 판정을 마쳤다.

이후 진법들의 공통 도구는 [블록 간 전달](all_bases/notes/common/LeanBlocks.md)과 [행 시계](all_bases/notes/common/LeanClock.md)다. 큰 구간을 일정한 폭의 행으로 나누고 현재 위치와 행 경계의 차이를 추적한다. 한 걸음에 행이 하나씩 진행되다가 같은 행을 반복하거나 건너뛰면, 같은 경계까지 필요한 실제 걸음 수가 달라진다. 아래에서는 각 진법에서 $P=b^h$, $Q=P/b$로 둔다.

### 6진법에서 필요한 차이는 두 걸음이었다

[처음 얻은 상계](base06/notes/SixSigned.md)는 0번 강과 비영 대표 두 개를 남겼다. [큰 올림의 위치 선택](base06/notes/SixCarry.md)과 [접두부 제거](base06/notes/SixIntervals.md)는 그 두 대표를 더 작은 문제로 옮겼다. 완결 경로에서는 다음 세 단계로 두 대표 자체를 합쳤다.

1. [첫 통과 시각](base06/notes/SixFirstExit.md)과 [진입값의 고정](base06/notes/SixLaunch.md)을 사용한다. $h=6^\ell+11$, $d=P-5h-4$에서 두 점은 $(Q+1)P-10$과 $(Q+1)P-8$로 환원된다. 비교 좌표는 9와 7이다. 7 쪽의 속도 6인 주기적 변위를 추적하면 [두 출발 상태](base06/notes/LeanSixLaunch.md)는 $(Q,9)$와 $(2Q+1,11)$이 된다.
2. [9 쪽의 진행 하계](base06/notes/SixHalf.md)와 [세 시간 구간](base06/notes/SixWindows.md)으로 반복이 가능한 시각을 제한한다. I·II는 $P/6+P/6^7$까지, III는 $2P/9$까지 조기 통과를 배제한다. II에서는 정확한 등식을 쓴다. [두 궤도의 추적](base06/notes/LeanSixRows.md)에서 행 반복은 4회와 6회다. 그 차이로 마지막 구간의 위상이 3으로 맞는다.
3. [부호를 허용하는 점화식의 귀납](base06/notes/LeanSixComplete.md)에서 $K=1294$의 위상 1 입력이 모두 1349로 가는 기초 사례를 큰 척도로 확장했다. [마지막 합류](base06/notes/SixMeeting.md)에 필요했던 [동기화 조건](all_bases/lean/Classification/Six/Signed/Scales.lean)까지 증명했다.

### 7진법에서는 42걸음의 차이를 다음 올림에 이용했다

[초기 계산](legacy/base07/Seven.md)과 [짧은 상계 비교](base07/notes/SevenHand.md)는 둘 다 합류류 수의 상계 3을 주었다. [위상별 지연](base07/notes/SevenDelay.md)에서 나온 [실제 궤도의 분리](base07/notes/SevenSeparation.md)는 처음 2만큼 떨어진 점이 $R$걸음 뒤 $(6/7-o(1))R$ 이상 벌어질 수 있음을 보인다. 이 간격을 이용해 [41개 정수 주변의 합류](base07/notes/SevenFirstMeeting.md)와 [작은 입력에서의 한쪽 반복](base07/notes/SevenLaunch.md)을 얻었다. 이 단계에서는 시작 위치를 골라야 했다.

전역 증명은 [계수 1의 첫 통과](base07/notes/LeanSevenExit.md)에서 출발한다. $h\ge8$, $i\le x_i<7^{h-4}$에서 위상 2와 4의 첫 통과는 각각 $(P-228,P+4)$, $(P-186,P+8)$이다. 이 시간 차이로 생긴 간격에 맞게 다음 이동량을 선택해 [마지막 블록에서 합류](base07/notes/SevenTerminal.md)시킨다. [직전 블록](base07/notes/SevenPenultimate.md)을 붙이면 허용 범위가 $P/7+48h$까지 늘어난다.

[네 블록 논증](base07/notes/SevenMeeting.md)은 계수를 4, 3, 2, 1 순서로 내린다. 첫 블록에서 시각 $Q$의 높이를 두 범위로 분리한 뒤 [큰 입력의 이른 통과](base07/notes/SevenEarly.md)와 [작은 입력의 지연](base07/notes/SevenWindow.md)을 적용한다. 손증명에서는 $h=7^\ell-\ell^2$와 97개 높이 구간을 쓰고, [Lean 증명](base07/notes/LeanSevenComplete.md)에서는 $h=7^\ell-300\ell$과 [66단계의 격자 비교](base07/notes/LeanSevenWindow.md)를 쓴다.

### 8진법에서는 두 비영 순환을 따로 처리했다

먼저 각 순환의 연속 250개 정수 구간에서 세 위상을 합쳤다. 큰 올림 뒤의 추가 걸음 수는 $(3,6,5)$에서 $8,3,1$이고 $(1,2,4)$에서 $26,7,0$이다. [첫 통과 정리](base08/notes/EightExit.md)는 블록 입구의 $7h+o(h)$까지, [직전 블록](base08/notes/EightGate.md)은 $P/8+49h$까지 허용 범위를 확장한다. 비교 좌표의 부호 때문에 실제 순환과 비교에 쓰는 순환은 서로 반대다.

- **실제 순환 $(3,6,5)$**에서는 [네 블록](base08/notes/EightCycle.md)의 범위 분리와 [계수 3의 지연](base08/notes/LeanCubic.md)이 핵심이다. 형식 증명에는 비용 비교 38회와 계수 2로의 변환 12회가 들어간다.
- **실제 순환 $(1,2,4)$**에서는 [계수 4 블록](base08/notes/EightFourth.md)이 입구 뒤쪽 $49/64$를 처리했다. 이는 시작점의 자연밀도가 아니다. $R=P/64$, $L=P/512$라 하면 [계수 5 블록](base08/notes/EightFifth.md)은 시각 $2Q$의 좌표가 $4L$ 이하이거나 $6L-35(h-2)$ 이상인 경우를 처리한다. 중간에 남으려면 [두 시점의 행 반복](base08/notes/EightTiming.md)이 필요하고, [지연 귀납](base08/notes/EightLag.md)이 이때 필요한 $w_{2R}>7R$을 배제한다.

[손증명](base08/notes/EightMeeting.md)과 [Lean의 최종 경로](base08/notes/LeanCubic.md)가 두 순환을 모두 다룬다. [마지막 8192행](base08/notes/LeanWindow.md)과 [세 위상의 합류](base08/notes/LeanOctal.md)는 공통으로 쓰인다.

### 십진법에서는 두 종류의 비영 순환에 다른 방법을 썼다

**$(3,6)$ 순환.** [도달 하한](base10/notes/LeanDecimalPairExit.md)과 [높이의 분리](base10/notes/LeanDecimalPairUpper.md)를 이용해 [두 위상을 같은 시각과 위상으로 정렬](base10/notes/LeanDecimalPairSort.md)했다. [첫 기초 사례](base10/notes/LeanDecimalFirstSeed.md)에서는 $K=9998$일 때 시각 10950의 허용 상태 2059개가 시각 6849에서 9993으로 모인다. 두 번째 기초 사례와 그 뒤의 귀납으로 [임의로 큰 척도에서의 동기화](base10/notes/LeanDecimalComplete.md)를 증명했다.

**나머지 여섯 위상.** [일반 시계](legacy/base10/DecimalUnits.md)가 전체 상계 8을 주었고 [두 칸 시계](legacy/base10/DecimalPairs.md)는 $9\mid X+e$인 위치에서 $(X+1,X+2)$, $(X+4,X+8)$, $(X+7,X+5)$를 각각 합쳐 5로 낮췄다. 이 단계에서는 대표 $X+1,X+4,X+7$이 남았다.

완결 경로에서는 [접미부의 자릿수 합 변화](base10/notes/DecimalTerminal.md)를 이용해 여섯 위상을 한꺼번에 맞춘다. 비교 위상 $p$와 남은 시간 $u$ 사이의 $2^u\equiv p\pmod9$가 핵심이다. [첫 통과](base10/notes/DecimalPassage.md)와 [직전 블록](base10/notes/DecimalGate.md)이 허용 범위를 $9h+o(h)$에서 $P/10+81h$까지 넓힌다. [이른 통과](base10/notes/DecimalEarly.md)와 [늦은 통과](base10/notes/DecimalSpeed.md)를 조합해 [임의의 시작점으로 확장](base10/notes/DecimalMeeting.md)했다.

[Lean의 국소 합류](base10/notes/LeanDecimalTerminal.md)에서는 370개 연속 정수 중 단위원 246개를 한 점으로 보낸다. [계수 5에서의 지연](base10/notes/LeanDecimalFive.md)은 높이 $0.0061P$ 이하의 입력이 시각 $0.20000001P$까지 $0.9P$에 도달하지 못함을 보인다. [단위원 전체](base10/notes/LeanDecimalUnits.md)와 앞의 $(3,6)$ 순환, 0번 강을 합치면 최종 판정은 $\gcd(x+e,9)=\gcd(y+e,9)$이다.

## 5. 일반화에 남은 도구와 우회 경로

전 진법의 연구 노트는 세 갈래다. `all_bases/notes/common/`은 여러 증명이 공유하는 환원, `rivers/`는 실제 강에 대한 결과, `comparison/`은 증명에 쓰는 보조 점화식을 다룬다.

### 같은 위상을 합치는 네 가지 방법

큰 접두부를 제거해 좁은 구간으로 보낸 뒤, 같은 나머지끼리 합치는 마지막 단계를 단순화해 왔다. 아래의 방법들은 6·7·10진법의 중간 상계를 얻는 데 사용했다. 가정한 비교 부등식이 같은 한, 마지막 절차를 바꾸어도 남은 위상 수는 바뀌지 않는다.

| 경로 | 얻는 것 |
|---|---|
| [부호 점화식 귀납](all_bases/notes/common/FiniteSigned.md) | 큰 매개변수를 낮추고 작은 기초 사례를 검증한다. 특정 이동량에서 직접 합류를 증명하는 데 유용하다. |
| [두 번 축소](all_bases/notes/common/TwoDescents.md) | 접두부를 두 번 제거하고 [거의 모든 이동량에서의 합류](all_bases/notes/rivers/RandomDrift.md)를 적용한다. |
| [한 번 축소](all_bases/notes/rivers/ChosenDrift.md) | 남은 구간을 올림 경계에 걸치도록 이동량의 자릿수를 선택한다. |
| [축소 생략](all_bases/notes/common/DirectEnding.md) | [올림 위치 선택](all_bases/notes/common/MovableClock.md) 뒤에 [PowerDrift](all_bases/notes/rivers/PowerDrift.md)를 바로 적용한다. 충분히 큰 $J$에서 법 $D$의 나머지를 지정하면서 $J\le d<2J$ 하나로 $[0,J^{1/16384}]$의 같은 위상끼리 동시에 합친다. |

[여러 구간의 동시 합류](all_bases/notes/rivers/SimultaneousIntervals.md)는 [공통 숫자 묶음의 조절](all_bases/notes/rivers/ClusterSwitches.md)을 이용한다. 첫 출력 폭과 자릿수 조건 아래 멀리 떨어진 집합들에도 한 이동량을 적용한다. [고정 이동량에서의 응용](all_bases/notes/rivers/FrequentIntervals.md)은 초기 몇 시각에 정수 오차를 허용할 때 이후 합류가 가능한 구간의 빈도를 다룬다. [이동량 구간 추정](all_bases/notes/rivers/ShiftedWindows.md)은 위치 크기 조건 아래 이동량 선택의 성공 비율을 준다. 미리 지정한 두 궤도가 해당 구간을 반드시 지난다는 보장은 별도로 필요하다.

### 반복 시각과 비교식이 알려 주는 범위

[위상 대칭성](all_bases/notes/common/PhaseSymmetry.md)은 높은 자리에서의 이동에 불변인 판정을 반복하는 방법이 어떤 위상들을 구별할 수 없는지 설명한다. 7진법과 십진법에서 나온 이 장애는 판정 방법의 한계다. 실제 강의 영구 분리를 뜻하지 않는다.

- 비교식 $x'=x+s_b(x)+a-s_b(t)$의 [선형 상계](all_bases/notes/comparison/LinearComparison.md)는 고정된 보폭에서 [한 구간의 행 반복 횟수](all_bases/notes/comparison/BoundedRepetitions.md)를 지수 $h$와 무관하게 제한한다. [자릿수 순서](all_bases/notes/comparison/BalancedPrefixes.md), [역방향 상계](all_bases/notes/comparison/AnyStride.md), [복귀 시간](all_bases/notes/comparison/SquareRootReturn.md)은 역순으로 시계를 읽는 비교를 다룬다.
- [길이에 따라 구간을 나누는 방법](all_bases/notes/comparison/IntervalSplits.md)은 양쪽 접두부를 한 자리씩 늘리면서 반대편 구간 경계에서 생기는 오차를 제한한다. [역순 배치와 복귀 시간의 개선](all_bases/notes/comparison/AdaptivePrefixes.md)으로 중간 단계의 여유 자릿수는 $O_b(\sqrt{p\log\log(10+p)})$면 충분하다. 역방향 최대 높이의 로그는 고정 진법과 보폭에서 $\gg_{b,q}a^2/\log\log(10+a)$다. [유한 검산](all_bases/notes/comparison/verify_adaptive_prefixes.py)은 짧은 입력 목록의 순서와 접두부 분리, 분할 비율을 대조한다.
- [극한 궤도](all_bases/notes/comparison/LimitPaths.md)의 양의 유한한 미분계수는 $b$의 정수 거듭제곱이다. [임계 속도](all_bases/notes/comparison/CriticalSpeed.md), [마지막 통과 시각](all_bases/notes/comparison/DepartureTimes.md), [통과 비용](all_bases/notes/comparison/CrossingCost.md), [로그 오차](all_bases/notes/comparison/LogarithmicError.md)는 이러한 제약을 구체적인 구간에서 쓰는 방법을 제공한다.
- [자릿수 가중치와 직선의 최적 상계](all_bases/notes/comparison/BernoulliLines.md)는 모든 $b\ge2$에서 성립하는 손증명 후보다. 각 자릿값 $d$에 $e^{-\lambda d}$에 비례하는 확률을 주고 양 축을 같은 누적분포 $V$로 바꾸면, 모든 극한 기록 경로에서 $V\circ f\circ V^{-1}$는 립시츠 연속이다. 계수 $a$에서 이 함수의 양의 도함숫값은 실제로 가능한 극한 직선 $(c,b^v)$가 주는 $e^{\lambda(a-c)}(\sum_d e^{-\lambda d})^v$뿐이다. 따라서 전체 증가량의 최적 상수를 직선만으로 구할 수 있다. 열린 직선 구간들이 조밀하다는 사실만으로 측도 1을 가정하지 않고, 양의 미분계수를 갖는 각 점을 확대해 증명한다.
- [두 가지 자릿수 가중치](all_bases/notes/comparison/TwoWeights.md)는 같은 직선이 두 가중치에서 최적인 경우를 다룬다. 시각 $1,b$의 왼쪽과 $1+1/(b+1)$ 근방의 자릿수 분포가 달라, 작은 뒤처짐을 다음 거듭제곱에서 같은 비율 이하로 줄일 수 없다. 이를 통해 늦은 시작에 일정한 속도 손실이 생김을 보인다.
- [속도 $b$와 그 위의 직선](all_bases/notes/comparison/FastLines.md)은 모든 $b\ge11$, $v\ge1$에서 속도 $b^v$의 첫 계수가 위 조건을 만족함을 부등식만으로 보인다. [직선의 실현과 유한한 기록](all_bases/notes/comparison/SupportedRecords.md)은 각 위상에서 $x(t)=b^v t+O_b(\log(2+t))$인 하나의 무한한 등식 궤도를 얻는다. 속도 $b$에서는 마감 위상 하나당 기록이 최대 네 개다. 이 결과는 비교 궤도의 존재 정리이며, 물리적 강의 모든 진입점이 그 궤도를 따르는지는 별도 문제다.
- [위상 제한이 없는 직선의 정확한 계수](all_bases/notes/comparison/SharpLines.md)는 모든 $b\ge2$, 정수 $v\ge1$에서 속도 $b^v$를 허용하는 최소 정수 계수가 $b^v-v(b-1)$임을 보인다. 각 행의 끝점에 가중치를 맞추고 큰 올림 전후에서 생기는 손실을 따로 센다. 작은 범위의 부등식은 유리수로 검사한다. 등호를 실현하는 예는 위상이 0이다. 영 아닌 라벨에서는 $v\ge2$일 때 계수의 불확실성을 $v$와 무관한 $2(b-1)-\lceil b/2\rceil$ 이하로 줄인다.
- [거듭제곱 속도의 종료 기록 수](all_bases/notes/comparison/HigherBand.md)를 제한했다. $b\ge128$, $3\le v\le b/16$에서 $b^v-v(b-1)$에 $\lceil b/2\rceil+v+5$부터 $\lfloor4b/5\rfloor$까지 더한 계수를 쓴다. 처음 목표에 닿기 전후로 서로 다른 두 가중치를 쓰고, 다음 한 자리 안에서 남은 시간의 질량을 비교한다. 마감과 동시에 닿거나 조금 못 미치는 경우도 포함해 종료 기록 수가 자릿수와 무관하게 유계다. [검산](all_bases/notes/comparison/verify_higher_band.py)은 두 가중치의 부등식과 큰 자리올림, 시계 이동을 다룬다.
- [유한 격자에서 얻는 가중치 상계](all_bases/notes/comparison/FiniteWeights.md)는 극한 함수를 직접 계산하지 않고, 모든 작은 구간에 부과되는 유리수 부등식으로 필요한 자릿수 하한을 찾는다. [거듭제곱 속도의 판정](all_bases/notes/comparison/PowerTrials.md)은 모든 $b\ge11$, $v\ge1$에서 등식 비교의 첫 속도 계수 $g_v$에 대해 $g_v\le A$를 $\Pi^0_1$ 명제로 표현한다. 위상 순서를 유지하는 상계 비교의 첫 계수는 양쪽 증서를 탐색하면 반드시 계산을 마칠 수 있다. 등식 비교에서 마지막 후보 변경을 판정하는 방법이나 실제 강의 전체 합류 추측을 이 논리 등급으로 낮추는 방법은 아직 얻지 못했다.
- [순환마다 드는 통과 비용](all_bases/notes/comparison/PhaseCharge.md)은 $b\ge100$의 모든 영 아닌 순환에서 $g_1\ge6$을 준다. 따라서 임계 계수가 모두 같은 $c\le0$이면 [한 가지 가중치로 네 블록을 연결하는 조건](all_bases/notes/rivers/WeightedBridge.md)의 수치 조건은 자동이고 조기 통과 가정이 남는다. [더 높은 속도와 위상](all_bases/notes/comparison/HigherCharge.md)은 $b\ge11$, $v\ge2$에서 영 아닌 순환에 필요한 계수가 위상 0보다 적어도 한 단위 더 큼을 보인다. 후보 범위의 길이는 해당 순환에서 $(b-1)/2$보다 작은 가장 큰 대표값 이하이다.
- [두 가중치를 쓰는 빠른 통과표](all_bases/notes/comparison/FastBand.md)는 $b\ge128$에서 모든 영 아닌 라벨에 공통인 정수 구간 $\lfloor3(b-1)/4\rfloor+4\le a\le\lfloor39b/50\rfloor+1$을 준다. 첫 통과 전과 통과한 뒤의 초과량에 서로 다른 가중치를 쓴다. 마감 위상마다 양의 선행 시간을 가진 기록이 하나로 결정된다.
- [한 자리 전체의 통과 비용](all_bases/notes/comparison/BlockCosts.md)은 낮은 자리 하나에 해당하는 $b$번의 등식 갱신 전체를 한꺼번에 과금한다. [짧은 자릿수 검사와 실제 합류 구간](all_bases/notes/comparison/ShortBand.md)은 이를 두 가중치의 구간별 선택과 결합한다. $b\ge11$에서 영 아닌 모든 라벨에 공통으로 쓸 수 있는 한 이동량이 존재한다. 행 경계의 양쪽에서 행 간격에 비례하는 폭을 처리하며, 행 번호로 보정한 위상이 같을 때 합류한다. 작은 범위는 정수 증서를 쓴다. 전체 행의 합류 판정은 아직 남는다.
- [모든 비영 라벨의 통과 비용](all_bases/notes/comparison/UniformSpeedGap.md)은 단위 시계에서 $a\le1$이면 임계 속도 $b$ 이상을 배제한다. $b\ge64$는 두 자리 부등식으로, 작은 범위는 [유리수 계산](all_bases/notes/comparison/verify_speed_gap.py)으로 처리한다. 실제 행에서는 $b\ge64$, $\delta+q\ge0$일 때 충분히 큰 깊이에서 $q$번째 묶음의 반복이 앞에서 이어진 한 번을 빼고 $b/2$회 미만이다.
- [위상 순서를 쓰는 통과 비용](all_bases/notes/comparison/PhaseSpeed.md)은 충분히 큰 모든 진법의 모든 비영 순환에서 정확한 식과 두 배 순서를 보존하는 상계식 각각의 가장 빠른 임계 속도가 $1$ 이하임을 보인다. $a_*\le1$이라는 가정이 필요 없다. 따라서 그 임계 계수에서 시작값이 $M$ 이하면 $x_i\le i+O_b(1+M+\log(2+i))$다. 정확한 등식의 임계 정수와 속도의 하한은 남는다.
- [여러 걸음의 자릿수 합 평균](all_bases/notes/comparison/GroupSpeed.md)은 속도 $b$의 경계를 정량화한다. 순환 길이가 $b^{3/4}$ 이상이면 $P$걸음 안에 $o(P)$에서 $bP-o(P)$까지 가는 것이 가능한 최소 계수는 $b/2+O_\epsilon(b^{3/4+\epsilon})$이다. 시작 시각은 임의로 허용한다. 같은 방향의 한계는 모든 순환에 대해 위상 분포로 표현한다. [정수 검산](all_bases/notes/comparison/verify_group_speed.py)은 올림이 큰 구간의 제외와 일의 자리 보정을 확인한다. 이 결과가 한 구간의 빠른 통과를 제한해도 여러 구간에 걸친 지연은 별도로 분석해야 한다.
- [두 계수 사이의 속도 상계](all_bases/notes/comparison/SpeedEnvelope.md)는 작은 자릿수 구간에 같은 상계를 다시 적용한다. 성장 임계값에서 속도 $b$의 경계까지 거리의 일정 비율을 남기면, $b$로 나눈 평균 속도에 $b$의 음의 거듭제곱만큼의 절약이 생긴다. 긴 순환에서는 예외 지수 하나에 필요한 기록 수를 $b(\log\log b/\log b)^{1/3}$ 차수까지 늘릴 수 있다. 늘어난 수는 기록 수 계산에 쓰이며 동시에 처리하는 물리적 블록 수는 이전 제한을 따른다. [유리수 검산](all_bases/notes/comparison/verify_speed_envelope.py)은 지수함수의 접선식과 시각·위치의 어긋남을 확인한다.
- [실제 궤도의 지연](all_bases/notes/comparison/AllTimeLag.md)에서는 $P=b^h$, $B=qP$, $d=B-Dh-q+1-a$로 두고 $q,a$를 고정한다. $O(h)$의 시작점에서 처음으로 기준선 $nB$보다 한 행 앞서는 시각 $\tau$는 $\log_b(q\tau/P)=h^{1/2+o(1)}$을 만족한다. 한 궤도의 진행 속도를 아는 것만으로 두 궤도의 합류 시각은 결정되지 않는다.
- [유한 조건에서의 환원](all_bases/notes/common/FiniteReduction.md)과 [짝짓기](all_bases/notes/common/FinitePairs.md)는 검사에 성공한 경우에 적용한다. [주기 2](all_bases/notes/comparison/OrderTwoReturn.md), [주기 2~6](all_bases/notes/comparison/ShortCycles.md), [전형적인 순환](all_bases/notes/comparison/TypicalCycles.md)에 대한 연구가 있다. [같은 주기에서 다른 거동](all_bases/notes/comparison/SparseCycles.md)은 주기만으로 동일한 탈출 규칙을 가정할 수 없는 이유를 보여 준다.

### 상계 비교식의 임계 계수와 속도를 결정하는 유한 검사

[성장 조건의 동치](all_bases/notes/comparison/GrowthEquivalence.md)는 $b\ge3$, $q\mid b$인 보폭과 지정한 위상 순서에서 다음 **부등식**을 다룬다. 시계는 $t=qi$이고, 위상은 법 $m$ 또는 법 $D$의 안정된 순환에서 정한다.

$$
 x(t+q)\le x(t)+s_b(x(t))+a-s_b(t).
$$

손증명에서 세 정수 임계값이 일치한다. 출발 높이에 대한 선형 상계가 처음 깨지는 계수, 유한한 높이에서 출발해 음수가 되지 않고 계속 갈 수 있는 첫 계수, 시계와 같은 규모로 성장할 수 있는 첫 계수가 같다. 이 값에서는 가장 빠른 속도를 유한 구간의 평행이동 반복으로 실현한다.

핵심은 공간의 자릿수를 한 자리씩 늘리면서 목표에 도달하는 데 필요한 시계의 자릿수와 비교하는 것이다. 두 자릿수의 차가 같은 구간을 길게 확보하면 올림 횟수가 줄지 않도록 잘라서 반복할 구간을 찾을 수 있다. 그 아래 계수의 유계성 검사와 이 반복 구간을 동시에 찾으면 어느 정수가 임계값인지 결정된다. [속도 검사](all_bases/notes/comparison/CertifiedSpeed.md)는 한 단계 더 빠른 속도를 이미 배제한 결과를 이용해 가장 빠른 속도 $b^v$의 지수까지 결정한다. 종료를 보이는 논증이며 실제 탐색량은 크다.

[유한 검산](all_bases/notes/comparison/verify_growth_equivalence.py)에서는 여유 있는 계수로 만든 920개 구간과 평행이동한 사본들을 확인했다. 위 손증명은 중간 상태를 낮출 수 있다는 점을 사용한다. 실제 디지털 강에서 부등호를 등호로 바꾸면 그 조작은 허용되지 않는다. 따라서 실제 강의 합류 판정이나 일반 추측의 결정가능성은 이 결과의 범위 밖이다.

### 임계 계수에서 실제 강으로 넘어가는 두 결과

[최초 통과 자료의 유한성](all_bases/notes/comparison/CriticalPassages.md)은 상계 비교식의 임계 계수 $a$와 가장 빠른 속도 $b^v$를 고정한다. 높이 $P=b^h$를 시각 $B=b^{h-v}$까지 처음 넘는 경우에 한해, 시각이 얼마나 앞서는지와 초과량은 $h$와 무관한 유한 목록에 들어간다. 시작 높이는 $h^{12}$까지 허용한다. 마감 시각의 위상으로 표시한 목록은 충분히 큰 $h$에서 줄어들기만 하므로 결국 일정하다. 이 결론은 **등식으로 진행하는 경로에도** 적용된다. 목록이 비어 있지 않다는 보장은 없으며, 등식의 장기적인 통과 가능성은 [3절의 역방향 점화식](all_bases/notes/comparison/CriticalPassages.md#3-a-single-inverse-tree-for-each-exact-triple)으로 옮길 수 있다.

[임계 계수에서의 실제 행 반복](all_bases/notes/rivers/CriticalRows.md)은 $b\ge3$에서 물리적 순환의 부호를 바꾼 뒤 그 상계 임계값으로 $d=P-Dh-a$를 정한다. 충분히 큰 $h$에서 $P b^{\lfloor\gamma\sqrt h\rfloor}$번째 행까지 반복은 전체를 통틀어 최대 두 번이다. 두 번이라면 첫 번째는 $h^{1+o(1)}$행 안이고 두 번째는 $B-O(1)$행 이후다. 초반 이후 한 번이라도 반복하거나 행 안의 부호 있는 위치가 음이 아닌 쪽으로 넘어오면, 반복 횟수로 보정한 위상이 같은 궤도들을 실제 고정 이동량에서 합칠 수 있다. 이 조건을 피한 궤도는 장시간 음의 구간에서만 움직여야 한다.

[통과 검산](all_bases/notes/comparison/verify_critical_passages.py)과 [실제 행 검산](all_bases/notes/rivers/verify_critical_rows.py)은 짧은 예제에서 좌표 변환과 걸음 수를 확인한다. 검산에는 임계값과 다른 계수, 작은 자릿수에서 반복이 두 번을 넘거나 행을 건너뛰는 예제도 포함한다.

### 지연 검사를 따로 하지 않는 유한성 환원

[작은 끝값의 목록](all_bases/notes/rivers/SmallTerminal.md)은 음수가 된 뒤 어디로 돌아오는지가 달라도, 충분히 높은 곳으로 돌아온다는 조건만으로 작은 끝값의 공통 후보를 제한한다. [행 내부의 추가 압축](all_bases/notes/rivers/SecondaryCompression.md)은 임계값 가정 없이 행 경계에서 $O(h)$ 안에 들어온 위치들을 두 구간에 걸쳐 $O((1+\log h)^p)$개까지 줄인다. 둘 다 이미 정해진 구간에 들어온 경로를 다룬다.

[부호 좌표의 높이 선택](all_bases/notes/common/SignedChoice.md)과 [합류류 개수 환원](all_bases/notes/common/HeightChoices.md)은 한 비영 순환에서 다음 조건 하나로 **모든 고정 이동량에 공통인 유한 상한**을 얻는 손증명이다. 부호를 바꾼 순환의 단위 시계 상계식에서 첫 성장 계수 $a$를 구한 뒤, 그 $a$에서 [정확한 식의 통과 정리](all_bases/notes/common/FiniteExit.md)의 결론이 성립해야 한다. 기존의 별도 지연 검사는 쓰지 않는다.

[여러 임계 계수의 정렬](all_bases/notes/common/PhaseChoices.md)은 한 순환을 높은 진법 거듭제곱만큼 시계를 이동해도 보존되는 집합들로 나눈다. 다음 집합의 임계 계수가 현재보다 1 작거나 전체 최댓값인 경우, 각 집합에서 위 통과 조건을 가정하면 큰 입력의 대표들을 최댓값을 갖는 집합들로 모을 수 있다. 마지막 부호 좌표를 세는 데에는 그 직전 집합의 임계 계수를 쓴다. [유한 예시](all_bases/notes/common/verify_phase_choices.py)는 이 전이 규칙을 만족하는 짧은 수열 2,036개를 검사한다. 모든 순환의 실제 임계값이 이 규칙을 따른다는 주장은 아니다.

### 같은 통과 조건으로 위상 수까지 줄이기

[거듭제곱 경계에서의 반복 통과](all_bases/notes/common/RepeatedPassages.md)는 위의 두 유한성 상한을 강화한다. 임계 계수들이 오르내리는 순서에 대한 제약도 없앴다. 길이가 $l$인 순환의 부호를 바꾸고, 두 배 연산이 차례로 넘기는 $g$개 집합으로 나눈다. $g$는 $l$과 진법의 어떤 거듭제곱을 모두 나누어야 한다. 상계 임계값이 가장 높은 집합이 $m_*$개라면 다음 조건에서 해당 라벨의 합류류 수가 **$l m_*/g$ 이하**다.

- 최댓값인 집합들에서는 그 계수에서, 나머지 집합은 각각 자기 임계값 이상이고 최댓값보다 작은 어떤 계수에서 등식의 초기 통과 조건이 성립해야 한다. 모두 자기 임계값을 써도 된다.
- $g=1$이면 위상 수 $l$ 이하이고, $g=l$이며 최댓값 집합이 하나라면 그 라벨의 합류가 따라온다.

처음에는 [작은 끝값의 목록](all_bases/notes/rivers/SmallTerminal.md)과 [행 내부 압축](all_bases/notes/rivers/SecondaryCompression.md)으로 경계 $b^jP^2$의 후보 수를 $h$의 로그에 대한 다항식으로 줄인다. 여기서 $P=b^h$다. 이후 큰 $j$에서는 한 후보가 마지막 합류에 부적합한 출구를 갖는 시점이 많아야 한 번이다. 그런 출구 다음에는 계속 허용되는 범위에 남기 때문이다. 따라서 모든 후보에 공통으로 쓸 수 있는 경계를 고른 후 실제 강에 배치할 수 있다.

[정수 검산](all_bases/notes/common/verify_repeated_passages.py)은 임계값 배열 3,279개에 대한 전이와 연속된 두 구간 378개에서의 실제 반복을 확인한다. 작은 예제에서는 부호 좌표의 가용 범위를 벗어나는 경우가 있어 그 이후를 실제 반복으로 따로 계산했다. 초기 통과 조건의 일반 증명과 최종 위상들이 여러 개 남을 때의 합류는 여전히 열려 있다.

[정확한 경로의 생존으로 완화](all_bases/notes/comparison/ExactLiftSurvival.md)는 각 집합의 상계 임계값에서 위 통과 마감 시각을 없앤다. 정해진 초기 시각의 충분히 큰 입력은 영원히 음수가 되지 않고, 작은 입력은 처음 두 시각에서 출발해 계속 생존하거나 고정된 시각까지 일찍 탈락한다는 조건이면 같은 $l m_*/g$ 상한이 나온다. 이 조건의 일반 증명은 남아 있다. 한편 높이와 시각이 $H$ 이하인 출발점 중 $T=b^{5\lceil\log_b H\rceil}$까지 생존한 경로의 서로 다른 끝값 수가 $(\log H)^{2+o(1)}$ 이하라는 부분은 **무조건적**이다. [검산](all_bases/notes/comparison/verify_exact_lift_survival.py)은 블록 연결과 정규화한 위상 전이를 확인한다.

[한 단계 더 작은 생존 문제](all_bases/notes/comparison/SurvivorRecursion.md)를 적용해 같은 조건에서 끝값 수 상계를 $(\log\log H)^{1/2+o(1)}$로 낮췄다. 다음 높이를 넘는 데 쓰인 시간의 첫 자릿수를 보존하고, 그 안에서 다시 작은 초기값과 시각의 생존 궤도를 센다. 이 결과는 상계 임계값에서만 쓰며, 한두 단위 높은 계수의 기록 목록 상계로 곧바로 옮길 수는 없다. [검산](all_bases/notes/comparison/verify_survivor_recursion.py)은 두 가지 시작 시각을 같은 시계로 옮긴 뒤의 궤도와 마지막 구간의 보완식을 확인한다.

[첫 음수 시각으로 여러 높이를 함께 세기](all_bases/notes/comparison/LifetimeWindows.md)에서는 임계 비교식이 $P=b^h$에 도달하지 못한 채 긴 시간 살아남는 높이를 센다. 시각과 초기 높이가 $P^{1-\epsilon}$ 이하라면 $[H,2H]$에서 예외는 $H^{1/2+o(1)}$개 이하다. 한 기록에서 출발한 궤도가 처음 음수가 되는 시각은 고정돼 있으므로, 그 기록이 설명할 수 있는 검사 높이들이 짧은 구간 안에 모인다. [검산](all_bases/notes/comparison/verify_lifetime_windows.py)은 종료 시각과 겹치는 구간의 계산을 확인한다.

[시작 시각의 양 끝 구간](all_bases/notes/comparison/StartingClocks.md)에서는 계수 $a_0+1$에서 작은 높이로 아주 일찍 또는 아주 늦게 시작한 비교식이 큰 높이로 끝나는 경우를 센다. 종료 시각의 규모를 바꾸어도 같은 기록을 거친 두 궤도는 하나의 검사에서만 살아남는다. [검산](all_bases/notes/comparison/verify_starting_clocks.py)은 시계 이동과 위상 보존을 확인한다.

[정확한 통과 계산](all_bases/notes/comparison/ExactLiftAlgorithm.md)에서는 같은 자릿수 구간의 계산을 다시 사용한다. 고정 진법에서 높이 $P=b^h$ 아래의 모든 시작점을 한꺼번에 검사하는 비용은 $P\,\mathrm{poly}(h)$다. 상계 임계값과 속도가 인증돼 있으면 다항식 크기의 초기 높이에서 최종 통과 표만 구하는 비용은 $\mathrm{poly}(h)$로 줄어든다. [명시적인 마감 시각 검사](all_bases/notes/comparison/ExactLiftDeadline.md)는 다음 구간에 진입할 때 약간 모자라도 회복을 허용한다. 여러 위상 집합의 임계값 차가 2 이상이면 전체 최솟값에 1을 더한 것만으로는 전순환의 통과를 보장할 수 없다. [계산 대조](all_bases/notes/comparison/verify_exact_lift_algorithm.py)와 [부호 및 회복 검산](all_bases/notes/comparison/verify_exact_lift_deadline.py)은 각각 유한한 예제와 비교했다.

[계수 한 단위의 효과](all_bases/notes/comparison/ExactLiftOneMore.md)를 보면, 계수 $A$의 상계 경로 $U$와 $A+1$의 정확한 경로 $x$가 같은 안정 위상일 때 $U-x\le b^2$가 처음으로 깨지려면 적어도 $b+4$자리의 올림이 필요하다. [여러 단위를 더하는 경우](all_bases/notes/comparison/ExactLiftMargins.md)에도 해당 나머지에서 허용할 수 있는 최대 차이와 첫 실패에 필요한 최소 자릿수를 계산한다. [한 단위 검산](all_bases/notes/comparison/verify_exact_lift_one_more.py)과 [여러 단위 검산](all_bases/notes/comparison/verify_exact_lift_margins.py)은 이 국소 계산을 확인한다. 무한히 많은 올림을 한꺼번에 처리하는 데에는 반복 상계의 크기나 위치에 대한 추가 조건이 있다.

### 서로 다른 위상을 마지막 자리올림에서 합치기

[유한한 통과 목록의 합류](all_bases/notes/rivers/PhaseBridge.md)는 마지막 구간에서 **시각 $P$보다 한 걸음 이상 먼저** 경계를 통과한 경우를 다룬다. 앞선 걸음 수 $\tau$와 초과량 $w$가 정해진 유한 범위에 있을 때, 같은 라벨에서 가능한 모든 쌍을 한꺼번에 합치는 자리올림을 설계할 수 있다. 각 궤도의 실제 위치에 따라 추가로 진행하는 걸음 수가 달라진다. 진법과 순환 길이가 서로소인 경우에도 적용된다.

[반복되는 이동량으로 구간 줄이기](all_bases/notes/rivers/RepeatedTranslations.md)는 자릿수 합 때문에 $T_{bj}=T_j$가 강제될 때 인접한 두 걸음에 서로 반대인 이동량을 넣는 방법이다. [연속된 차수에서의 합류](all_bases/notes/rivers/ThickBridges.md)는 같은 조기 통과 목록을 합칠 수 있는 차수들이 임의로 긴 연속 구간을 이룸을 보인다. 시작 차수 $H$에서 확보한 길이는 $\gg_b\log\log H/(\log\log\log H)^{42}$이다. 따라서 모든 입구가 그 목록에 도달하는 차수 사이의 간격이 유계이면 충분하다. 주기가 유계이고 진법이 충분히 클 때 반례가 있다면 두 예외 기록 목록의 합이 이 길이에 비례하는 수준까지 커지는 차수가 무한히 많다. 이 성장을 배제하는 일은 남았다. [검산](all_bases/notes/rivers/verify_thick_bridges.py)은 반복 항의 배치와 위상, 구간의 손실 합을 확인하고 작은 실험에서 마지막 자리올림보다 폭이 좁아지는 경우를 별도로 센다.

[연속 구간의 자리올림 합](all_bases/notes/rivers/CarryCost.md)은 앞부분에서 일일이 지정하는 이동량을 자릿수 합 하나로 대체한다. 길이 $Y$인 마지막 구간마다 자리올림 개수의 합을 아래에서 제어해 초깃값의 범위를 줄인다. 그 결과 시작 차수 $H$에 대해 적어도 $\exp((\log\log H)^{1/2-\xi})$개의 연속된 차수에서 같은 표를 합칠 수 있다. $\xi>0$은 임의로 작게 고정할 수 있다. 앞의 반례에 필요한 기록 수 하한도 함께 커진다. [검산](all_bases/notes/rivers/verify_carry_cost.py)은 자리올림 합과 음수 좌표에서의 이동식을 확인한다.

[짧은 자릿수 열의 구성](all_bases/notes/rivers/PackedColumns.md)은 작은 배수에서는 지정한 차이를 정확히 만들고 모든 큰 배수까지는 부호를 살린 평균을 제어한다. [연속 배치의 길이](all_bases/notes/rivers/LongPlacements.md)는 이 평균에서 오차가 커질 수 있는 구간에만 추가 자리올림을 배치한다. 이제 $\log T\gg_b\log\log H/(\log\log\log H)^{209}$이고, 특히 임의의 고정 $\xi>0$에 대해 적어도 $\exp((\log\log H)^{1-\xi})$개의 연속된 차수에서 같은 조기 통과 목록을 합친다. 앞의 짧은 주기 조건 아래 이 정도까지도 늘지 못하는 예외 기록 목록이라면 합류가 따른다. 그런 목록 상계는 미해결이다. [검산](all_bases/notes/rivers/verify_packed_columns.py)은 여러 소인수가 있는 진법의 곱셈, 자릿수 열의 겹침, 회전과 부호 합을 확인한다.

[연속 배치의 거듭제곱 하한](all_bases/notes/rivers/PowerPlacements.md)은 $H$에서 시작하는 합류 구간의 길이를 $T\ge(\log H)^c$까지 늘린다. $c>0$은 고정된 진법과 자료에서 일정하다. [짧은 구간 합의 조절](all_bases/notes/rivers/MeanWindows.md)로 큰 이동을 여러 번에 나누고 정수배 위치에서 생기는 변화를 보정한다. [여러 크기의 자리올림을 한 덧셈에 넣기](all_bases/notes/rivers/CarryMask.md)로 $b^p$번의 갱신에 필요한 총 자리 수를 $O_b(p)$로 묶는다. 따라서 위의 짧은 주기 조건에서 반례가 있으려면 두 기록 목록의 크기 합이 무한히 많은 $n$에서 $(\log n)^c$ 이상이어야 한다. 이 합이 $(\log n)^{o(1)}$임을 증명하면 그 주기에서는 끝난다. 아직 간극이 있다. [구간 검산](all_bases/notes/rivers/verify_mean_windows.py), [자리올림 검산](all_bases/notes/rivers/verify_carry_mask.py), [실제 좌표 검산](all_bases/notes/rivers/verify_power_placements.py)은 정수 항등식과 유한 예를 다룬다.

[두 크기의 합류 배치를 포개기](all_bases/notes/rivers/NestedPlacements.md)에서는 큰 진법에 한해 더 강한 결론을 얻는다. 작은 배치의 세 번째 앞 블록 안쪽에서 출발하면 늦은 반복을 강제하는 직사각형이 있다. 큰 배치의 출구는 조기 통과 시각의 차이만큼 이 직사각형의 행 번호가 옮겨지고, 행 안의 오차는 작다. 이로써 $H$부터 길이 $\asymp_b(\log H)^2$인 구간에서 지정한 비율 이상의 차수마다 조기 통과표를 합칠 수 있다. 모든 차수를 요구한다면 길이 $\gg_b\log H$인 연속 구간들이 있다. 짧은 주기의 반례는 $B_1(n)+B_2(n)\gg_b(\log n)^2$를 무한히 자주 만족해야 한다. [검산](all_bases/notes/rivers/verify_nested_placements.py)은 두 배치에서의 통과 시각과 접두부, 행 이동을 확인한다.

[같은 차수에서 여러 통과표의 합류 지정](all_bases/notes/rivers/CommonHeight.md)에서는 하나의 정수 $h$와 미리 정한 유한 개의 이동 $h+\delta_i$에 대해 서로 다른 계수와 라벨의 시각 보정을 함께 설계한다. 마지막 행을 읽을 때 쓰는 거듭제곱의 크기를 서로 다르게 두어 다른 시험의 기록들이 한꺼번에 선택되는 일을 피한다. 각 실험의 물리적 배치는 별개다. 전체 합류를 지정하면 그 라벨의 자연 출구 최소 순위가 결국 $\rho_\infty$일 때 표에 없는 출구가 시험마다 $\rho_\infty-1$개 이상 필요하다. [정수 검산](all_bases/notes/rivers/verify_common_height.py)은 자리올림, 높이 이동, 실험별 시차와 위상식을 확인한다.

[연속 경계의 독립적인 시각 지정](all_bases/notes/rivers/ConsecutivePrograms.md)은 이동량의 차이를 작게 유지하면서 중간 계산에서 값이 같은 항들을 먼저 구분한다. 큰 진법에서 같은 너비의 연속 블록에 서로 다른 합류 시각을 지정할 수 있다. $b\ge4$이면 공차 $b-1$인 이동량을 써서 한 경계 쪽으로 접근하는 임의 길이의 유한 열에 같은 표를 배치할 수도 있다. 하나의 실제 강이 이들 위치를 차례로 지날 때 적용되는 조건이다. 같은 위상의 항에는 같은 보정값을 쓰며, 표를 피하는 궤도는 별도로 다뤄야 한다. [검산](all_bases/notes/rivers/verify_consecutive_programs.py)은 중간값의 분리와 연속 경계의 접두부를 대조한다.

[임계 계수에서의 중간 출구](all_bases/notes/rivers/CriticalExits.md)는 주기보다 합류류가 더 많을 수 있는지 따로 다룬다. 한 궤도는 $\asymp_b\sqrt h$개 연속 경계 가운데 많아야 한 곳에서만 행 검사를 벗어난다. 주기 초과가 실제로 생기려면 첫 경계에서 폭 $\Delta Q+O_b(h^3)$인 띠에 서로 다른 출구가 $\gg_b\sqrt h$개 있어야 한다. 마지막 구간을 시간과 위치에서 함께 옮기면 대부분의 예외 경로는 여러 중간 경계에서 $b^{h^\xi}$보다 큰 초과량을 가져야 한다. 여기서 $0<\xi<1/4$다. [검산](all_bases/notes/rivers/verify_critical_exits.py)은 작은 차수에서 부호 좌표가 유효한 부분까지 실제 걸음을 대조한다.

[중간 경계에서 필요한 초과량](all_bases/notes/rivers/DeepBands.md)을 더 크게 잡을 수 있다. 주기 초과가 있다면 $o_b(\sqrt h)$개를 뺀 모든 검사에서 각 중간 위치는 $kQ+Q-Qb^{-\sqrt h/\log\log h}$를 넘어야 한다. $Q=P/b$ 한 칸에 거의 이르는 초과량이다. 앞의 [생존 궤도 계산](all_bases/notes/comparison/SurvivorRecursion.md)에서 얻은 통과 기록을 서로 다른 마지막 시계가 공유하지 못한다는 점을 이용한다.

[임계값보다 1 큰 경우](all_bases/notes/rivers/OneAboveExits.md)에도 밀도 1인 높이 집합에서 중간 출구가 한 궤도당 최대 한 번이라는 결론을 얻었다. 시계 구간 $[T,bT)$에서 $T$를 빼면 계수가 정확히 임계값으로 돌아온다. 이때 작은 입력부터 시작한 부분이 목표에 도달하거나 음수가 되는 시점을 [여러 높이에 걸쳐 제한](all_bases/notes/comparison/LifetimeWindows.md)한다. 마지막 구간에서의 공간 이동량은 $kQ$에서 $(k-1)Q$로 바뀐다. 이 결론은 계수 $a_0+2$에는 아직 적용하지 않았다.

[계수가 2 큰 경우](all_bases/notes/rivers/TwoAboveExits.md)에는 밀도 1인 높이 집합에서 같은 시작점이 연속한 두 검사에 모두 중간 출구를 만드는 인덱스가 $(\log h)^{1/2+o(1)}$개 이하다. 시작점 전체에 걸친 합집합에 대한 상계다. 시작 시각의 양 끝 구간을 제외하면, 끝에 남는 양의 궤도가 시작할 수 있는 시각과 그 앞의 깊이도 함께 제한된다. 검사 사이에 빈칸을 둔 반복은 아직 배제하지 못했다.

[중간 시차를 고르는 방법](all_bases/notes/rivers/IntermediateLag.md)은 두 통과의 앞선 시각 차이가 $q$일 때, 위상과 맞는 $1\le k<q$를 지정하면 자연밀도 1의 높이에서 실제로 그 시차로 두 궤도를 합칠 수 있음을 보인다. 같은 높이에서 여러 쌍을 시험할 수 있으나 필요한 이동량은 쌍에 따라 다르다. 이동량을 선택할 때 이미 쓴 합들과 그 뒤의 합들을 구분하기 위해, 지정한 합 하나만 바꾸는 자릿수 쌍을 마련한다. [정수 검산](all_bases/notes/rivers/verify_intermediate_lag.py)은 이 변화와 실제 시차의 합동식을 확인한다.

[허용 시차와 출구 개수의 관계](all_bases/notes/rivers/RankIntervals.md)는 쌍마다 다른 이동량을 고를 때 생기는 문제를 다룬다. 먼저 이동량 선택에 앞서 모든 후보가 들어갈 수 있는 공통 출구 집합을 정한다. 그 뒤 두 후보를 합칠 때마다 일정 범위에서 보존되는 출구 개수와 모순이 생긴다. 이로부터 **허용 높이의 하밀도가 양수**이고 마지막 계수 $C$의 서로 다른 통과 시각이 충분히 떨어져 있으면 합류한다. 예를 들어 순환 길이가 $\ell$일 때 최소 시각 차이가 $\ell(1+1/2+\cdots+1/(\ell-1))$보다 크면 된다. 높이의 밀도와 시각 간격은 각각 조건으로 남아 있다. [정수·유리수 검산](all_bases/notes/rivers/verify_rank_intervals.py)은 시차 분수와 공통 출구 집합을 확인한다.

[마지막 높은 기록의 위상으로 세는 높이](all_bases/notes/rivers/HeightDensity.md)는 모든 간격 $C-c_r$이 1 이하일 때의 밀도 조건을 다룬다. $R=\lfloor(\log b/\log\log b)^{1/3}\rfloor$라 하자. 순환 길이 $\ell=gu$에서 $g$는 $b$의 소인수만 가진 최대 약수다. $\ell\le b/R$, $g\ge R$, 또는 $u>1$이고 $b$의 법 $u$에서의 곱셈 위수가 $u^{3/5}$ 이상인 경우 중 하나가 성립하면, 사용할 수 없는 높이의 상밀도는 $O(1/R)$ 이하이다. 이때도 위의 통과 시각 간격 조건은 별개로 남는다. [정수 검산](all_bases/notes/rivers/verify_height_density.py)은 위상의 일치 조건과 주기 집계를 확인한다.

[여러 마지막 계수의 시차를 함께 쓰는 판정](all_bases/notes/rivers/TableIntervals.md)에서는 같은 가정에서 $C$부터 $C+\lceil(\log b)^a\rceil$까지의 통과표를 **공통의 높이 집합**에서 쓸 수 있다. 여기서 $a\ge1$은 임의로 고정한 상수다. 출구 개수가 감소하는 순서까지 반영하여, 각 단계에서 허용 시차를 가장 촘촘하게 제공하는 표를 고를 수 있다. 이 판정이 모든 실제 표에서 성공하는지는 아직 모른다. [유리수 검산](all_bases/notes/rivers/verify_table_intervals.py)은 합성 자료에서 직접 계산과 그래프 판정을 대조한다.

[통과 시차 그래프](all_bases/notes/rivers/LeadGraph.md)에서는 같은 출구 집합에 가능한 시차 검사를 모두 적용한다. 초기에 도달한 두 점의 자료를 $\tau_i<\tau_j$ 순으로 놓고 $1\le k\le\tau_j-\tau_i$에서 $2^k\chi_i=\chi_j$인 $k$가 하나라도 있으면 두 점을 잇는다. 등호의 경우도 포함된다. 모든 진법에서 높이의 자연밀도 1인 집합에 대해, 실제로 나타난 표 안의 출구들은 서로 연결되지 않은 꼭짓점들이다. 그러므로 표가 모든 입력을 덮는 높이의 **상밀도**가 양수이면 같은 라벨의 합류류 수는 그래프의 최대 독립집합 크기 이하다. 예컨대 시각의 최소 차이가 $\ell-1$ 이상이면 이 조건에서 합류한다. 표 밖의 경로에 관한 가정은 여전히 남는다. [검산](all_bases/notes/rivers/verify_drift_tests.py)은 위상과 시차, 독립집합의 두 정의를 대조한다.

[절반을 넘는 기록 손실](all_bases/notes/rivers/HalfCell.md)은 합류에 쓸 수 있는 높이가 양의 밀도를 갖기 위한 조건을 줄인다. 충분히 큰 진법에서 연속한 $J_*-\Delta-3-S$개의 회전 묶음마다 $C-c_r\le1$이거나 이른 기록이 없는 묶음이 하나만 있으면 된다. 이 조건에서는 $C$부터 $C+S$까지의 표가 동시에 작동하는 높이의 하밀도가 적어도 $1/200$이다. 묶음의 크기는 항상 $b/2$ 미만인데, 긴 순환에서 한 번의 실패가 같은 묶음에서 $0.503b$에 가까운 수의 기록을 소모한다. 이 차이 덕분에 위상 주기에 대한 별도 조건을 없앴다. $S$는 $\log b$의 고정 거듭제곱까지 허용한다. [유리수 검산](all_bases/notes/rivers/verify_half_cell.py)은 균등분포에서 필요한 부등식과 순환 덮개, 기록 사슬을 확인한다. 한 단위 이내의 묶음이 충분히 자주 존재하는지는 아직 미해결이다.

[출구 위상과 순환의 타일링](all_bases/notes/rivers/ExitTiles.md)에서는 $Dh$ 근처에 모인 출구들의 위상 집합을 본다. 충분히 큰 진법에서 예외가 되는 높이의 비율은 0으로 간다. 주어진 작은 이동량에서 이 집합을 순환 위로 어떻게 옮겨도 서로 다른 색을 받게 하는 색칠이 존재하며, 필요한 색의 수는 더 큰 이동량에서의 출구 수 이하다. 출구가 모두 이 구간에 있고 두 출구 수가 같다면, 그 위상 집합의 평행이동들이 서로 겹치지 않게 순환 전체를 덮는다. 원점 근처 출구와 $Dh$ 근처 출구가 함께 나타나지 못하는 경우도 얻었다.

[제한된 최소 출구 수](all_bases/notes/rivers/TileRanks.md)는 $k\le b^{b^{a/c}}$에서 출구 수의 최솟값을 구하고 $a$에 대한 하극한을 취한 뒤 $c$를 키워 얻는 정수 $r$이다. 위 통과표가 양의 하밀도로 모든 입력을 덮는다는 조건에서 **$r\mid\ell$** 이고, 각 이동량의 합류류 수는 $r$ 이하이다. 합류류 수 자체의 약수 조건은 증명하지 않았다. [검산](all_bases/notes/rivers/verify_exit_tiles.py)은 순환 색칠과 타일링의 동치, 두 곳의 자릿수 선택 및 출구 수 비교를 확인한다.

[이어서 통과하는 구간의 표](all_bases/notes/rivers/NextTables.md)에서는 $C$에서 적용한 위의 절반 초과 손실 조건 아래 바로 다음 계수 $C-1$도 살핀다. 증명된 전이만 사용하고 나머지는 미정으로 남긴다. 확정된 위상 중 이른 통과와 마감 시점의 미달이 각각 $n_+,n_-$개이면 $r\le\ell-\min(n_+,n_-)$이다. 두 종류가 모두 있으면 $r$은 진약수이므로, 특히 **$\ell$이 소수라면 그 라벨에서 모든 이동량의 합류**가 따른다. 두 종류의 존재를 일반적으로 증명한 것은 아니다. [검산](all_bases/notes/rivers/verify_next_tables.py)은 인접 구간의 부호와 계수, 전이 후 위상을 실제 정수 사상과 비교한다.

[어떤 입력이 이 목록에 들어오는가](all_bases/notes/rivers/PhaseBridgeEntry.md)에서는 임계 계수 $A$의 통과 가정과 속도 및 마감 시각 조건 아래 최종 블록의 진입 오프셋이 $[0,2Dh]$ 또는 $[P-h^a,P+Dh+o(h)]$에 있으면 충분함을 보인다. 여기서 $a$는 임의의 고정 양의 정수다. 충분히 큰 진법에서는 통과 가정에서 속도와 마감 시각 조건도 따라온다. [정수 검산](all_bases/notes/rivers/verify_phase_bridge.py)은 이중 자리올림과 개별 시차의 계산을 확인한다.

이 두 구간으로 들어가는 과정은 충분히 큰 진법에서 다음과 같이 해결된다. 단, **비영 순환 전체의 부호를 바꾼 뒤 상계 임계값 $A$에서 등식의 초기 통과 조건이 성립한다는 가정**이 필요하다.

1. [지연 복구](all_bases/notes/rivers/PhaseBridgeDelay.md)는 높은 자리올림을 골라 지연량을 $b$로 나누는 과정을 반복한다. [속도 $b$ 통과](all_bases/notes/comparison/SpeedB.md)로 그 과정을 $P/b^2$에서 시작할 수 있다.
2. [마지막 통과 시각의 격자](all_bases/notes/rivers/PhaseBridgeGrid.md)는 고정된 수만큼 더 높은 계수에서도 너무 빠른 반복을 막는다. [직전 두 블록](all_bases/notes/rivers/PhaseBridgeBlocks.md)을 거치면 $Q=P/b$에 대해 처음 반복한 행이 $3Q$ 직후 $h^3$ 이내인 경우만 남는다.
3. [연속된 거듭제곱에서의 양자택일](all_bases/notes/rivers/PhaseBridgePowers.md)은 이 예외를 없앤다. 궤도가 모든 중간 거듭제곱에서 기준선 바로 아래를 따라가면서도 통과를 피하려면, 서로 다른 자릿수에서 생긴 부족량들이 하나의 짧은 목록에 속해야 한다. 각 부족량을 허용하는 지수를 세면 그 목록만으로는 모든 지수를 덮을 수 없다.
4. 따라서 위 가정에서 모든 앞선 궤도를 같은 자리에 배치한 유한 통과 목록으로 보낼 수 있다. **충분히 큰 진법에서는 이 가정이 성립하는 한 라벨의 모든 강이 합류한다.** [유한 검산](all_bases/notes/rivers/verify_phase_bridge_powers.py)은 시계 이동, 올림 보너스, 최초 및 후속 귀환, 시간과 위치의 접두부 제거를 확인한다.

[여러 부분집합의 임계값이 다른 경우](all_bases/notes/rivers/PhaseBridgeSeveral.md)에는 각 집합에서 자기 임계값의 통과를 가정한다. [세분한 격자에서의 시간 하한](all_bases/notes/rivers/PhaseBridgeSubdivisions.md)이 임계값 차이에 대한 추가 제한을 없앤다. 이때도 첫 통과 목록으로 들어간 궤도는 합류하지만, 마지막 경계를 넘어 고정된 유계 구간에 떨어지는 별도 후보가 있다. 두 후보군의 합류는 이 정리로 확정되지 않는다. [이동과 격자의 정수 검산](all_bases/notes/rivers/verify_phase_bridge_several.py)도 함께 둔다.

[되풀이되는 출구의 유일성](all_bases/notes/rivers/RecurringPassages.md)은 같은 가정 아래 임계값이 최댓값보다 낮은 집합을 다룬다. 마지막 시각으로 환산한 위상마다 충분히 큰 모든 높이에서 출구가 하나로 정해진다. 마지막 두 구간을 잘라 보면 되풀이되는 출구들은 매 높이에서 서로 순열을 이룬다. 같은 위상에 두 출구가 있다면 자릿수를 골라 둘을 세 걸음 이내에 한 상태로 보내 이 순열과 모순을 얻는다. 이때 걸음 수는 두 출구의 공통 기준 시각 이후로 센다. 낮은 집합에서 경계 위쪽으로 가는 위상 수를 $p_+$, 전체 순환 길이를 $\ell$, 부분집합 수를 $g$, 최댓값을 갖는 부분집합 수를 $M$이라 하면 합류류 수는 $\min\{\ell M/g,1+p_+\}$ 이하이다. $p_+=0$이 항상 성립하는지는 아직 모른다. [정수 검산](all_bases/notes/rivers/verify_recurring_passages.py)은 두 종류의 충돌과 위상 회전을 다룬다.

[유계 대표점 정리](all_bases/notes/rivers/BoundedRepresentatives.md)는 위 두 구간으로 출구가 모인다는 가정에서 출발한다. 임의의 상수 $B>0$에 대해, $d\equiv2-A\pmod{D}$인 수 중에서 임의로 큰 이동량 $d$를 골라 $b^{b^{Bd}}$까지의 모든 시작점이 $0,\ldots,m-1$ 중 하나와 만나도록 할 수 있다. 높이에 상한을 둔 출구 개수의 최솟값이 정수라서 생기는 안정성을 쓴다. 모든 $d$에 대한 결론은 아니다.

[대표점으로 환원하는 범위의 반복 확장](all_bases/notes/rivers/RepresentativeTowers.md)은 임계 계수에서 모든 높이를 다룬다는 가정을 없앤다. 충분히 큰 진법에서 $n\le p\le3n/2$인 거듭제곱 $b^p$ 바로 아래의 연속한 이동량들을 고른다. 첫 단계에서 두 출구 수가 같으면 이전 강의 조기 통과표에 도착한 점들이 작은 대표점 $0\le v<m$과 만나고, 이 대표점들이 훨씬 큰 입력 구간의 모든 출구를 차지한다. 다음 단계는 그 구간 전체를 다시 사용한다. $s$단계까지 실패하는 이동량은 $3\min(s,3)(\ell-1)+3(s-3)_+(a-1)$개 이하이며 $a=1+O((\ell\log b/b)^2)$다. 단계마다 입력 상한의 지수 탑이 한 층씩 높아진다. [검산](all_bases/notes/rivers/verify_representative_towers.py)은 같은 출구 집합에서 비교하는 순위와 정수 계산을 대조한다.

[모든 라벨에서 동시에 고정되는 출구 수](all_bases/notes/rivers/CommonRectangle.md)는 이동량의 구간과 지수의 구간을 하나씩 골라 그 안의 모든 조합에 같은 라벨별 순위를 준다. $n\to\infty$에서 이동량 비율이 적어도 $b^{c_b n^{2/3}}$이고 지수 구간의 양 끝은 거듭제곱 탑의 층수가 적어도 $c_b n^{1/3}$만큼 다르다. 순위는 라벨마다 $1+O((\ell\log b/b)^2)$ 이하다. 한 이동량에서 지수를 바꿔도 입력의 분할은 유지되며, 다른 이동량을 만드는 접두부 안에 옮겨 넣으면 색 이름의 순열만 허용된다. 특정 거듭제곱 근처의 연속한 이동량에서는 $0\le v<m$에 모든 색이 들어 있다. [검산](all_bases/notes/rivers/verify_common_rectangle.py)은 분포의 이동, 같은 순위 선택, 실제 궤도에서의 분할을 확인한다.

[지정된 출구 하나와의 합류](all_bases/notes/rivers/TargetPassage.md)에서는 같은 안쪽 경계에서 어느 위상으로든 갈 수 있게 미리 준비한다. 경계 위쪽의 한 점이 실제로 어디에 도착하는지를 본 뒤, 그 점의 유계 대표점과 만나는 쪽을 택한다. 따라서 모든 조기 통과를 지정된 한 점과 합칠 수 있어 합류류 상계가 $\min\{\ell M/g,\max(1,p_+)\}$로 줄어든다. 이로써 충분히 큰 진법에서 각 부분집합의 임계값 통과 가정과 $p_+\le1$이면 합류가 따른다. 서로 다른 두 위쪽 출구끼리의 합류는 남아 있다. [정수 검산](all_bases/notes/rivers/verify_target_passage.py)은 두 높이의 출구 수 비교와 모든 목표 위상을 동시에 준비하는 계산을 확인한다.

[앞서 출발한 궤도를 골라 합류시키기](all_bases/notes/rivers/LocalTargets.md)는 충분히 큰 진법에서 위의 두 구간 가정을 없앤다. 고정된 이동량에서 $M$까지 출발한 궤도 중 목표를 위상마다 따로 정할 수 있다. $M$ 이후 거리 $O(M/(\log_b\log_b M)^c)$ 안의 길이가 유계인 구간에서, 원하는 길이의 고정된 입력열을 그 목표들과 합치게 할 수 있다. 한 라벨의 모든 실제 합류류를 길이 $m$인 구간에 나타나게 할 수도 있다. 이때 구간 안에서 출발한 점이 앞선 궤도와 나중에 만나는 것이지 앞선 궤도가 이 구간 자체를 방문할 필요는 없다.

[여러 이동량에서 같은 출발점 쓰기](all_bases/notes/rivers/JointTargets.md)는 서로 다른 음이 아닌 정수 이동량을 유한 개 주고, 각 이동량마다 먼저 출발한 목표를 따로 정할 수 있게 한다. 출발점에 요구한 나머지가 각 목표와 같은 라벨을 주는 경우, 임의로 큰 한 정수에서 출발해 모든 이동량에서 각각의 목표와 합류할 수 있다. 이동량 사이의 간격에는 제한이 없다. 먼저 고정된 출구 분할 안에 이동량마다 다른 접두부를 넣고, 그 안쪽의 이동량을 모두 같게 맞춘다. [접두부별 색 배열](all_bases/notes/rivers/PrefixColumns.md)에서는 원래 강의 한 라벨에 합류류가 두 개 이상 있으면 자릿수 합이 서로 다른 접두부의 유한 목록 위에 모든 색 조합이 나타나야 한다. [검산](all_bases/notes/rivers/verify_joint_targets.py)은 서로 다른 접두부로 보내는 계산과 자리올림 후의 낮은 부분 및 분할의 대응을 대조한다.

[더 작은 거듭제곱에서 대표값 얻기](all_bases/notes/rivers/ShortRepresentatives.md)에서는 시작점들이 모두 0번 행에 들어가도록 높이를 골랐다. [시작 구간의 동시 압축](all_bases/notes/rivers/GroupedStarts.md)과 주기 궤도에서의 대기를 결합하면 [길어지는 구간의 목표 지정](all_bases/notes/rivers/GrowingTargets.md)이 가능하다. 충분히 큰 진법과 고정된 이동량에서 $R=(\log_b\log_b X)^{1-4\eta_b}$로 둔다. $\eta_b=\exp(-(\log\log b)^{3/2}/2)$이다. 한 라벨에서 위상별로 $X$ 이하의 목표를 하나씩 정하면 $X$ 바로 뒤에 길이 $R$의 구간을 골라 그 라벨의 각 시작점을 지정한 목표와 합류시킬 수 있다. 합류점은 전부 $X+Xb^{-R}$ 이하다. 구간의 위치는 목표에 따라 미리 준비한 유한 목록 중에서 고른다. 앞선 궤도가 이 짧은 구간을 직접 지나야 한다는 결론은 아니다. [검산](all_bases/notes/rivers/verify_growing_targets.py)은 압축, 지수의 순서, 두 가지 진입 방식과 최종 위상을 검사한다.

[한 위상에서 합류류를 나열하는 방법](all_bases/notes/rivers/PhaseWords.md)은 같은 나머지의 점에도 서로 다른 목표를 지정한다. 길이 $t$에 따라 공차를 $O_b(t\log(2+t))$로 고르면 한 라벨에서 가능한 모든 합류류의 배열이 그 공차로 나타난다. 따라서 두 합류류가 실제로 다르면 한 위상을 읽을 때 길이 $L$의 연속된 색 배열 수의 로그가 적어도 $\sqrt{L/\log L}$의 상수배여야 한다. 국소 합류 정리가 주는 상계는 $o(L)$이다. 두 상하계는 양립한다. [검산](all_bases/notes/rivers/verify_local_targets.py)은 같은 위상의 서로 다른 자리와 수직 이동량, 마지막 보정의 위상식을 대조한다.

[여러 묶음을 동시에 나누는 방법](all_bases/notes/rivers/ParallelWords.md)은 필요한 공차를 $O_b(\log^2(2+t))$로 줄인다. 항의 번호를 이진수로 읽으며 각 묶음의 절반을 높은 자리로 옮기고, 한꺼번에 낮은 자리로 번호를 복사한 뒤 높은 자리를 역순으로 없앤다. 반례가 있다면 앞서 다룬 연속 색 배열 수의 로그는 적어도 $L/\log^2(2+L)$의 상수배다. [검산](all_bases/notes/rivers/verify_parallel_words.py)은 한 번의 이동을 실제 정수로 대조하고 길이가 긴 경우 높은 자리의 유무를 따로 저장해 계산한다.

[배열 안에서 독립적으로 선택하는 자리](all_bases/notes/rivers/DenseSites.md)는 등차수열 조건을 빼고 원하는 합류류를 지정할 수 있는 자리 수를 늘린다. 한 위상의 길이 $L$인 열에서 적어도 $L/\sqrt{\log L\log\log L}$의 상수배만큼 자리를 미리 고르면 그 위에 임의의 합류류 배열을 실현할 수 있다. 무작위로 택하는 것은 구성에 쓰는 공통 이동량들이다. 실제 강의 자릿수 분포에 확률적 가정을 두지 않는다. [검산](all_bases/notes/rivers/verify_dense_sites.py)은 올림의 분산과 자릿수 합이 같은 두 가지 기록 및 작은 구역의 분할을 대조한다.

### 마지막 계수를 올리면 남는 문제

[마지막 계수를 올리는 방법](all_bases/notes/rivers/RaisedCoefficient.md)으로 **충분히 큰 모든 진법에서, 각 회전 부분집합이 자기 상계 임계값에서 초기 통과 조건을 만족하면 한 라벨의 모든 강이 합류**한다. 임계값이 서로 달라도 된다. 앞의 $p_+$는 이전 배치에 관한 값이다. 새 배치에서는 끝의 계수를 $C=1-\lfloor b(\Lambda-\eta_b)\rfloor$로 잡아서 두 번째 출구 목록이 생기지 않는다. 두 배 궤도에서 $O(\log b)$번 안에 나머지가 $(b-1)/2$ 이하가 되는 순간을 이용하면 전 높이 통과 정리의 초기 조건을 얻는다.

임계값 통과를 전혀 가정하지 않아도 마지막 세 블록의 합류에 충분한 입력 범위를 얻는다. $P=b^h,\ Q=P/b$이고 $a_0$가 안정 순환 전체의 상계 임계값일 때 $\Delta=C-a_0$라 하자. 끝에서 네 번째 블록에서 첫 행 반복이 $3Q<i<(\Delta+4)Q$에 일어나고 그 뒤 재반복 없이 중간 깊이로 끝나는 경우가 남는다. 이 구간의 길이는 $P$의 $2\eta_b+2/b$ 비율 이하이다. 이는 가능한 시각에 대한 길이 추정이다. 실제 궤도가 여기에 들어갈 확률을 뜻하지 않는다. [정수 검산](all_bases/notes/rivers/verify_raised_coefficient.py)은 초기 나머지와 두 부호의 점화식, 시계 이동을 확인한다.

[통과와 근접 기록의 안정화](all_bases/notes/comparison/StableRecords.md)는 임계값 통과 가정 없이 성립한다. 상계 임계값에서 가장 빠른 속도가 $b^v$이고 $n$이 충분히 크다고 하자. 높이 $n^{12}$ 이하에서 출발한 정확한 경로가 시각 $b^n$까지 $b^{n+v}$에 도달하거나 그 아래로 $n^5+1$ 이내에 남았다면 이후 무한히 계속되고 같은 속도를 유지한다. 기록의 개수가 먼저 안정되고, 그다음 기록 자체가 안정된다. 다만 기록 집합이 비어 있을 수도 있다. 위 블록 문제에 적용하면 남는 시각은 $3Q<i<(3+\Delta)Q$로 줄어든다. [정수 검산](all_bases/notes/comparison/verify_stable_records.py)은 앞뒤 기록을 잇는 부호식과 올림 차수의 변경을 확인한다.

[실제 경로의 첫 단위 속도 계수](all_bases/notes/comparison/FirstUnitCoefficient.md)는 위 기록 집합이 비어 있으면 다음 계수에서도 기록이 안정됨을 보인다. 한 칸씩 계수를 올리면 충분히 큰 진법의 각 최소 회전 집합 $\mathcal P$에서 $x(t)/t\to1$인 등식 경로가 존재하는 최소 정수 $c_{\mathcal P}$에 도달한다. 이때 모든 위상에 기록이 하나씩 있다. $a_0\le c_{\mathcal P}\le C$이고, 첫 반복 뒤의 집합을 $\mathcal P$라 하면 아직 처리되지 않은 시각은 $3Q<i<(3+C-c_{\mathcal P})Q$이다. 그중에서도 $q=3+C-c_{\mathcal P}$에 대해 시각 $qQ$에서 큰 높이로 시작해 끝까지 음수가 되지 않는 경우만 남는다. 모든 큰 초기값의 거동은 아직 확정되지 않았다. [정수 검산](all_bases/notes/comparison/verify_first_unit.py)도 함께 둔다.

[등식 경로의 최대 임계 속도 달성](all_bases/notes/comparison/ExactAttainment.md)은 출발값을 매번 바꿔 얻은 극한 직선을 한 무한 경로로 실현한다. $a_*$를 등식 경로가 $o(P)$에서 출발해 $O(P)$ 시간에 $P$의 고정 비율까지 갈 수 있는 첫 계수라고 하자. 이 계수의 최대 극한 속도 $V=b^v$를 각 위상에서 실제로 달성한다. 무한히 살아남는 임의의 등식 경로에서도 $x(b^n)/b^n$은 0 또는 $V$ 이하의 $b$의 정수 거듭제곱으로 수렴한다.

[등식만 쓰는 성장 경계](all_bases/notes/comparison/ExactFloor.md)는 초기 높이 $H$에서 가능한 최대 높이 $K_a(H)$가 $O(H)$로 묶이지 않는 첫 계수를 $a_{\rm f}$로 정의한다. $a_0\le a_{\rm f}\le a_*$이며, $a_{\rm f}$에서 모든 위상별로 $\log_b K_a(H)\ge H/(b-1)-O(\sqrt{\log H\,\log\log\log H})$다. 거의 모든 차수 $h$에서 $Dh+a_{\rm f}-2$ 이하인 입력부터 $b^h-(h+1)^4$까지 도달하는 실제 등식 경로를 뽑는다. 이 경로들은 차수별로 달라도 된다. 시계 지수와 $h$의 차이가 무한 부분수열에서 유계이면 $a_{\rm f}=a_*$가 된다. [검산](all_bases/notes/comparison/verify_exact_floor.py)은 정렬된 접두부와 위상의 이동을 다룬다.

[수명이 속하는 차수의 폭](all_bases/notes/comparison/JumpLifetime.md)은 정확한 등식의 $a_{\rm f}$에서 큰 입력까지 처리한다. 감소 시계의 도약점을 이용하면 한 궤도가 실패를 일으키는 차수가 $O_b(1+\log_b^* h)$개로 제한된다. 그 덕분에 자연밀도 1의 높이에서 시작 높이가 $b^{h-\lceil(\log h)^{1/2+\epsilon}\rceil}$ 이하인 모든 경로가 선택한 마감 전까지 위 또는 아래로 빠져나간다. 기존보다 더 긴 시계를 허용했다. [검산](all_bases/notes/comparison/verify_jump_lifetime.py)은 마지막 한 입력의 차이와 도약점에서 계수가 변하는 경우를 포함한다.

[오른쪽 끝에서의 세분](all_bases/notes/comparison/AlignedDeficits.md)은 위 최대 속도 경로와 $c_{\mathcal P}$의 단위 속도 기록 경로에서 양방향 오차를 $O_b(\log t)$로 줄인다. [임계 속도를 내는 시작값](all_bases/notes/comparison/CriticalLaunches.md)은 충분히 큰 진법에서 $a_*$의 최대 속도 경로가 고정된 시계와 위상의 각 진행에서 자연밀도 1이며, 위상이 같으면 같은 시계에 결국 만난다는 결론이다. $a_*=c_{\mathcal P}$이면 $V=1$이고, $a_*<c_{\mathcal P}$이면 $V\le1/b$이다. 이 결과만으로 실제 강이 고르는 예외 입력까지 처리되지는 않는다. [정수 검산](all_bases/notes/comparison/verify_exact_attainment.py)은 공간과 시계의 차수가 다른 부호식과 위상별 충돌을 확인한다.

[기록별 초기값](all_bases/notes/comparison/RecordLaunches.md)을 보면, 목표에 조금 못 미치는 기록을 가진 위상에서는 시각 0 또는 1의 모든 충분히 큰 허용 초기값이 단위 속도로 계속 간다. 따라서 남은 예외는 **조기 통과 기록을 가진 위상**에서만 가능하다. 그 위상에도 시각 0에서 출발하는 임의로 큰 성공 사례가 있다. 예외가 되려면 시각 $qQ$부터 시계를 다시 센 깊이 $x$가 $l=3(c_{\mathcal P}-a_0)$에 대해 $0\le j\le J_b-l-2$인 모든 $j$에서 $x(jQ)>jQ+J_b Q/b$를 만족해야 한다. 한 번이라도 이 경계를 넘지 못하면 이미 처리한 두 구간에 들어간다. [정수 검산](all_bases/notes/comparison/verify_record_launches.py)은 초기값과 위상의 일치, 세 걸음 충돌, 접두부 계산을 확인한다.

[중간 깊이의 개수](all_bases/notes/comparison/IntermediateCounts.md)는 $c_{\mathcal P}+1$에서 길게 진행하다가 중간에 멈추는 경우를 센다. 이런 끝값 하나가 생기려면 아래 높이의 서로 다른 기록이 $K=J_b-3(c_{\mathcal P}-a_0)-6$개 이상 필요하고, 이것들은 다음 높이의 기록을 만들 때 쓸 수 없다. $u=|\mathcal P|$라 하면 예외를 허용하는 지수의 상밀도는 $u/K$ 이하이고 각 지수에서 가능한 중간 끝값 수의 평균은 $bu/K$ 이하이다. 모든 부분집합에서 $C-c_{\mathcal P}\le1$이면 한 라벨의 합류류가 유한하다는 귀결을 얻는다. 예외가 드문 것만으로 합류에 필요한 특수한 지수를 고를 수 있는지는 별도 문제다. [정수 검산](all_bases/notes/comparison/verify_intermediate_counts.py)은 평행이동과 기록 수 비교를 확인한다.

[큰 부족량에서의 다음 기록](all_bases/notes/comparison/LargeDeficits.md)에서는 $B=b^n$일 때 $B/(2b)$ 이상의 부족량을 한 구간 더 추적한다. $c_{\mathcal P}+1$에서 이렇게 큰 부족량으로부터 얻는 높은 다음 기록은 한 위상당 최대 세 개뿐이다. 부족량이 작은 경우에는 바로 전 높이에서 $b-2$번 연속으로 전이를 거친 기록이어야 한다. 따라서 순환에 속하지 않는 긴 사슬이 나타나는 빈도에도 상계가 생긴다. 높이가 바뀔 때 서로 다른 순환들을 하나로 합치는 문제는 남아 있다. [정수 검산](all_bases/notes/comparison/verify_large_deficits.py)은 유한한 사슬의 길이와 점화식의 접두부 처리를 확인한다.

[연속 예외의 위상 순서](all_bases/notes/rivers/RecordRuns.md)는 마지막 두 블록 앞에 $N=J_b-\Delta-3$개 블록을 붙인다. 한 번이라도 두 진입 구간에 들어가면 그 뒤는 합류하므로, 예외 궤도는 이 블록 전부에서 행을 정확히 한 번씩 반복해야 한다. 이때 검토할 위상의 순서는 $Q=b^{h-1}$에 대해 두 배 작용의 $1+(b-1)Q$제곱을 각 부분집합 안에서 재표기한 것이다. $h$의 합동류를 골라 이 순열을 길이 $\ell$인 하나의 순환으로 만들 수 있다. 따라서 간격 $C-c_{\mathcal P}$가 양수이고 조기 통과 기록을 가진 위상이 $\min(N,\ell)$개 미만이면 합류한다. $N$이 $\ell$ 이상이라는 보장은 없다.

[두 방향의 위상 검사](all_bases/notes/rivers/PhaseRectangles.md)에서는 예외 경로가 각 블록 안에서 행을 반복한 뒤에도 여러 번 검사받는다는 점을 썼다. $D=b-1$, $\ell=gu$에서 $g$는 소인수가 모두 $b$를 나누는 $\ell$의 최대 약수다. $\ell\ge b^{3/4}$, $g\le b/(100\log b)$이고 $D$의 최대 소인수가 $2000(\log b/\log\log b)^{1/3}$보다 크면 적당한 높이 등차수열에서 두 검사가 모든 위상을 덮는다. 이때 각 부분순환의 첫 단위속도 계수에서 단 하나의 위상이라도 마감 시점에 유계 거리만큼 미달하는 기록을 가지면 그 라벨은 모든 이동량에서 합류한다. 비교식의 시계 0에서 충분히 큰 시작값이 전부 성공하는 위상 하나만 있어도 된다. [추가 산술 조건의 예외 수](all_bases/notes/rivers/ExceptionalOrders.md)는 $X$ 이하에서 $X\exp(-(\log 2-o(1))\log X/\log\log X)$ 이하다. 모든 위상에서 조기 도달만 일어나는 경우가 남으므로 이 수를 원래 추측의 반례 개수에 적용할 수는 없다. [검산](all_bases/notes/rivers/verify_phase_rectangles.py)은 두 좌표 이동과 위상 합동식, 짧은 회전 및 소인수 조건을 검사한다.

[지수함수를 쓴 격자 추정](all_bases/notes/rivers/ExponentialGrid.md)은 위의 $J_b$를 $J_*=\lfloor b\omega/(4000\log b)\rfloor$로 바꾼다. 여기서 $\omega=1-U-a_0/b$는 [속도 상계](all_bases/notes/comparison/SpeedEnvelope.md)의 매개변수다. 연속으로 다루는 블록의 수는 모든 비영 순환에서 적어도 $b/(\log b)^3$ 차수이고, 길이가 $b^{3/4}$ 이상인 순환에서는 $b/\log b$ 차수이다. 이전 추정의 높이별 기록 수와 별개로 초기 높이와 통과 시각을 동시에 제어한다. [유리수 검산](all_bases/notes/rivers/verify_exponential_grid.py)은 미분 부등식과 이산적인 합산을 확인한다.

[계수별 출구 수와 평균](all_bases/notes/comparison/LayerCounts.md)은 계수 차이가 1 이하라는 가정을 없애고 **충분히 큰 진법의 모든 라벨**에 상계를 준다. $v_r=C-c_r$, $N=J_*-\Delta-3$, $v_*=\max_r\min_{0\le i<N}v_{r+i}$로 두자. $H_X=1+\log(2+e+\log_b^* X)$일 때 시작점 $X$까지 한 라벨의 합류류 수는 $O_b(H_X^{\max(0,v_*-1)})$이다. 연속해서 예외가 되려면 해당하는 모든 블록을 통과해야 하므로, 그 안에서 계수 차이가 제일 작은 블록 하나를 골라 센다. $g\le N$이면 $v_*=C-\max_r c_r$이다. 모든 라벨을 더해도 $O_b(H_X^{\lfloor2b\eta_b\rfloor})$여서 이전의 추가 로그 인자가 사라진다. 이 지수는 일반적으로 0이라고 할 수 없다. [정수 검산](all_bases/notes/comparison/verify_layer_counts.py)은 연속 접두부 제거와 기록 손실의 합을 확인한다.

### 초기 통과 조건 없이 남는 두 칸

[높이에 대한 명시적 하한](all_bases/notes/comparison/FiniteMesh.md)에서는 속도 상계가 적용되는 높이를 진법에 대해 추적한다. $c_r$에서 조기 통과 기록이 하나라도 있으면 더 작은 자릿수에서 각 위상에 맞는 유한 비교 경로를 꺼낼 수 있다. [두 단위 높은 계수의 통과](all_bases/notes/comparison/TwoUnitTransfer.md)는 그 경로를 $c_r+2$에서 따라간다. 중간의 큰 자리올림에서는 이미 밟은 높이를 기준으로 다시 출발한다. [유한 경로 검산](all_bases/notes/comparison/verify_finite_mesh.py)과 [두 단위 검산](all_bases/notes/comparison/verify_two_unit_transfer.py)은 거대한 거듭제곱의 열거 없이 부호식과 추적 한계를 확인한다.

[한 단위의 유한 증서](all_bases/notes/comparison/OneGapTest.md)는 임의의 음이 아닌 $D$의 배수를 더할 수 있는 부호 비교가 언제나 마감 시각에 유계 오차로 도달하는지를 다룬다. 각 위상과 시계마다 도달 가능한 최솟값 한 개를 갱신한다. 특정 꼴의 한 차수에서 검사가 통과하는 것이 이 강한 명제와 동치이고, 더 작은 차수의 지연 검사도 충분하다. 모든 순환에서 통과한다는 결론이나 실패를 유한하게 판정하는 절차는 얻지 않았다. [검산](all_bases/notes/comparison/verify_one_gap_test.py)은 작은 도달집합의 전수 계산과 최솟값 갱신을 비교한다.

[첫 단위 속도 계수의 유한 구간](all_bases/notes/comparison/FiniteUnitBracket.md)은 충분히 큰 진법에서 최소 회전 궤도마다 상계 비교를 유한 차수에서 검사한다. 통과하는 첫 계수를 $d_r$라 하면 $d_r\le c_r\le d_r+2$이고 $d_{r-1}\le d_r+1$이다. 어떤 위상에서든 한 번의 근접 통과를 얻으면 [두 단위 위에서 추적](all_bases/notes/comparison/FiniteTracking.md)해 부호 비교의 마감 결손을 제한할 수 있다. 검사에 쓰는 시계 수는 $b^{o(b)}$로, 작은 계산이라는 보장은 없다. 연속 예외에서 두 번째 층이 필요하려면 $c_r=d_r$가 필수이고, $c_r=d_r+2$이면 그 궤도는 예외에 쓸 수 없다. [정수 검산](all_bases/notes/comparison/verify_finite_unit_bracket.py)은 유한 상계 갱신을 전수 도달집합과 비교하고 두 단위 추적의 이동식을 확인한다.

[유한 차수에서 두 단계 손실을 합산](all_bases/notes/comparison/FiniteLayers.md)할 때는 실제 첫 단위 계수 대신 유한 하한 $d_r$를 쓴다. $d_r$의 기록이 뒤늦게 사라지는 차수는 따로 세므로, 마지막 삭제 시점을 몰라도 임의의 유한 구간에서 누적 손실에 상계를 줄 수 있다. 처음 남은 기록의 수와 추가 비용은 높이가 고정된 거듭제곱 탑으로 제어한다. [검산](all_bases/notes/comparison/verify_finite_layers.py)은 두 좌표와 부분함수 및 삭제 시점이 달라지는 유한합을 확인한다.

[단위 속도 계수의 단계별 하한](all_bases/notes/comparison/UnitTrials.md)은 $d_r$에서 출발해 많아야 두 번 값을 올리며 결국 $c_r$가 된다. 직선 주위만 검사해도 된다는 사실과 한 번의 실패가 그 뒤의 모든 차수로 전파된다는 귀납을 함께 쓴다. 충분히 큰 각 진법에서 $c_r\le A$는 모든 단계의 하한이 $A$ 이하라는 전칭 검사와 동치이고, 진법을 고정하면 각 단계의 비용은 차수에 대해 다항식이다. 마지막 변경의 시점은 판정하지 못한다. 전체 합류 문제의 결정 가능성은 따르지 않는다. [구현과 검산](all_bases/notes/comparison/verify_unit_trials.py)은 작은 범위에서 직접 계산과 구간 재사용 결과를 대조한다.

[종료가 보장되는 기록표 계산](all_bases/notes/comparison/TerminalTables.md)은 각 궤도의 유한 검사를 많아야 세 차수 더 진행해 $d_r\le p_r\le c_r$를 정한다. $p_r+2$부터 논증에서 정한 범위까지는 각 위상에 기록이 하나씩 남으면 계산을 멈춰도 된다. 극한 회전값을 미리 알지 않고도 모든 궤도가 동시에 조기 통과하는 계수 구간을 고를 수 있다. 주기 2에서는 계산한 두 선행 시간이 다르면 그 라벨의 합류가 따른다. 차이가 반드시 생긴다는 결론은 없다. [구현과 검산](all_bases/notes/comparison/verify_terminal_tables.py)은 음수 상태를 포함한 표를 두 번째 구간의 양수 좌표에서 계산한다. 작은 모형에서 부호식의 범위를 벗어나는 경우도 두 계산이 모두 거부하는지 확인한다.

[전체 합류류 수 상계](all_bases/notes/rivers/LogStarBound.md)는 충분히 큰 모든 진법에서 별도 통과 가정 없이
$$
                    R_b(e;X)\ll_b 1+\log(2+e+\log_b^* X)
$$
를 준다. 실제로 $C-c_r$이 얼마든지 첫 행 반복을 시각 $(j+C-c_r-2)Q$ 이전에 끝냈으면 두 단위 정리를 적용할 수 있다. 따라서 계수별 평균을 계산할 때는 두 칸만 남는다. 한 단위에서도 이 통과를 보인다면 같은 방법으로 시작점의 크기에 무관한 유한성이 따라온다. 그보다 강한 라벨별 합류는 별도 문제다.

[속도 $b$에서 지연 줄이기](all_bases/notes/comparison/BoostedShift.md)는 아래 단계의 끝값을 한 칸 뒤로 옮긴 경우를 다룬다. 그 다음 구간에는 자릿수가 하나 더 있는 올림이 생긴다. 이때 시계의 지연을 $b$배씩 줄이고 마지막 두 구간에서 서로 다른 위치의 수를 로그의 고정 거듭제곱으로 제한한다.

[한 번 전이한 뒤의 개수](all_bases/notes/comparison/ImageLoss.md)를 세면 $H_X=1+\log(2+e+\log_b^* X)$에 대해
$$
                        R_b(e;X)\ll_b(1+\log H_X)^{p_b}
$$
를 얻는다. 여기서 $p_b$는 진법을 고정하면 정해지는 유한한 정수다. 이전 상계 $O_b(H_X)$보다 점근적으로 작지만 여전히 $X$에 의존한다. 한 칸 뒤로 옮긴 기록들의 다음 상태 수만 높이에 대한 평균에서 유계여도 유한성이 따른다. [검산](all_bases/notes/comparison/verify_boosted_shift.py)은 옮긴 좌표에서의 점화식과 전이 횟수에 따른 개수의 부등식을 확인한다.

### 충분히 큰 진법에서 합류류 수의 유한성

[속도 $b$의 상계](all_bases/notes/comparison/SpeedBCeiling.md)는 짧은 구간에서 위치와 시간의 접두부를 함께 떼어 낸다. 정규화한 평균 속도가 1을 넘으면 위치와 시간의 차이가 정수 간격을 여러 번 통과한다. 그 구간마다 가중치를 합산할 때 손실이 생기므로 계수가 $4b$ 이하여도 정규화한 속도의 상한이 $1+O(b^{-1/12})$이다.

[속도 $b$의 통과 표](all_bases/notes/comparison/SpeedBRecords.md)는 이 상계와 통과 뒤의 더 낮은 계수를 함께 쓴다. 계수 $b+c_r$에서는 앞당겨진 시간과 초과량이 모두 유계이고, 정확한 점화식의 이른 출발에서는 마감 위상마다 기록이 하나다. [유한성 논증](all_bases/notes/rivers/FiniteClasses.md)은 앞의 한 칸 이동에서 생기는 경로를 이 표에 연결한다. 다음 상태가 위상마다 하나뿐이므로 높이에 대한 평균을 취한 뒤에는 시작점 상한을 없앨 수 있다.

[빠른 통과의 차수 상계](all_bases/notes/comparison/FiniteFastAgreement.md)는 같은 위상에서 서로 다른 두 기록이 계속 남으면 목록의 크기보다 많은 차수에서 충돌해야 함을 보인다. 이 방법으로 높이가 고정된 거듭제곱 탑 이내에 속도 $b$의 통과 기록이 위상당 하나로 줄어든다. 속도 1의 경우에는 기록이 아예 사라질 수 있어 같은 논증만으로 존재를 결론짓지는 않는다. [검산](all_bases/notes/comparison/verify_finite_fast_agreement.py)은 충돌을 일으키는 차수열과 부호가 다른 입력의 계산을 대조한다.

[속도 $b$의 유한 높이 추정](all_bases/notes/comparison/FiniteSpeedB.md)은 계수에 일정한 여유가 있으면 통과가 앞당겨지는 시간을 진법의 다항식으로 제한한다. 특히 0 위상에서는 작은 자릿수까지 내려가면 자리올림으로 오차가 사라져 $x_i=bi+b-A$를 정확히 따른다. 마감 시각에 초과량 $b-A$로 처음 도달한다.

[두 상태로 정해지는 통과 기록](all_bases/notes/comparison/TwoStates.md)은 한 순환의 위상 중 $D/2$의 바로 아래와 위를 $l,r$로 놓고, 두 값 사이에 충분한 여유가 있는 계수에서 적용한다. 마감 직전 남는 정수는 $0,-1$ 두 가지뿐이다. $b$의 배수인 시계마다 직전과 현재의 위상 비트를 읽으면 두 상태 중 어느 것이 남는지 정해진다. 항상 $01$인 경우에는 두 값이 실제로 모두 가능하고, 실제 강에서도 $D$만큼 떨어진 채 임의로 긴 구간을 지나는 예가 있다. 이 예에서 이동량은 구간 길이와 함께 바뀐다.

그 결과 충분히 큰 진법 $b$마다 유한한 상수 $K_b$가 존재해 모든 $e\ge0$에서 전체 합류류 수가 $K_b$ 이하다. 이 손증명은 아직 Lean으로 확인하지 않았다. [검산](all_bases/notes/comparison/verify_speed_b_records.py)은 접두부 변환과 기록의 충돌 항등식 등을 확인한다. 진법 하한의 명시적인 값과 비영 라벨마다 합류류가 정확히 하나라는 결론은 아직 얻지 못했다.

[전형적인 시작값에서 단위 속도](all_bases/notes/comparison/TypicalLaunches.md)는 $c_r$에서 위상과 시작 시각을 고정하면 무한히 진행하면서 $x(t)/t\to1$인 시작 높이가 해당 나머지류 안에서 밀도 1임을 보인다. 조기 통과 기록으로부터 만든 성공하는 초기값의 간격을 확률적으로 제어한 뒤, 가까운 두 궤도가 거의 모든 평행이동에서 합류한다는 결과를 쓴다. 또한 한 칸 밀린 경로가 계수 $c_r+1$에서 $c_r$로 바뀌는 특별한 경우에는 밀도 1의 자릿수에서 이 결론을 쓸 수 있다. 특정한 강이 예외 집합만 따라가는 가능성까지 배제한 것은 아니다. [검산](all_bases/notes/comparison/verify_typical_launches.py)은 두 가지 부호식의 좌표 변환을 다룬다.

[국소 자릿수 분포](all_bases/notes/rivers/LocalDigits.md)는 시작 구간의 위치에 제한을 두지 않고 서로 다른 시각에 임의의 정수 이동량을 미리 지정해도 적용된다. 입력의 자릿수 몇 곳을 함께 바꿔 우선 여러 자릿수 합을 똑같이 이동한 뒤, 이전의 합을 보존하면서 마지막 합만 바꾼다. 같은 이동량 열을 따르는 두 입력의 차가 $m$의 고정 배수라면, 임의의 긴 구간에서 거의 모든 입력 쌍이 같은 시각에 합류한다. [정수 검산](all_bases/notes/rivers/verify_local_digits.py)은 두 종류의 변경과 자리올림을 검사한다.

[임계계수에서 짧은 구간의 출발](all_bases/notes/comparison/LocalLaunches.md)은 이 결과를 $c_r$에 적용한다. 구간 길이가 끝점 로그보다 빠르게 커지면 어느 위치에서든 실패 비율이 0으로 간다. 더 짧은 구간도 주변 자릿수 합의 변화가 작으면 되므로 [미리 설계한 연속 높이](all_bases/notes/rivers/PowerPlacements.md)에도 적용된다. 한 단위 높은 계수에서 지정된 입력을 해제하는 경우를 포함한다. 예외 경로가 임의로 택하는 큰 입력 전체의 성공은 아직 보이지 않았다.

[한 단위 높은 계수의 기록 분리](all_bases/notes/comparison/ProjectedRecords.md)에서는 두 기록이 합쳐질 때 사라지는 선행 기록을 센다. 한쪽이 순환에 있으면 다른 쪽의 전체 이력을, 양쪽이 순환 밖이면 양쪽 이력을 센다. 그래서 $c_r+1\le C$일 때 같은 마감 위상의 서로 다른 결손 $e,f\le b^{\delta n}$은 임의의 고정 $\delta<1/2$에서 $|F(e)-F(f)|\to\infty$를 만족한다. [검산](all_bases/notes/comparison/verify_record_separation.py)은 부분함수와 부호 있는 자리 변화를 다룬다.

[접두부를 통한 합류](all_bases/notes/comparison/PrefixCapture.md)와 [선형 간격 정리](all_bases/notes/comparison/LinearDeficits.md)는 더 작은 결손은 직접 분리한다. 도달 기록에 크기 0, 미도달 기록에 그 결손을 부여하면, 같은 마감 위상에서 크기가 $\kappa_b n^2/\log n$ 이하인 두 기록은 같거나 크기 차가 $\kappa_b n$ 이상이다. 특히 서로 다른 선행 시간을 포함한 모든 도달과 $\kappa_b n$ 미만의 결손을 합쳐도 위상당 하나 이하다. 이 결과는 어떤 시작 시각에도 적용되지만, 그런 기록이 존재한다는 증명은 따로 필요하다. [접두부](all_bases/notes/comparison/verify_prefix_capture.py)와 [해제 시각](all_bases/notes/comparison/verify_linear_deficits.py)의 정수 계산을 검산했다.

[두 결손의 동시 해제](all_bases/notes/comparison/SimultaneousRelease.md)에서는 두 결손의 차가 작다는 가정 없이, 차수를 바꿔 둘을 같은 접두부 안에 넣는다. [정렬된 기록](all_bases/notes/comparison/AlignedRecords.md)은 이를 실제 궤도가 만드는 중첩된 기록 집합에 적용한다. $c_r+1$에서 한 경로라도 $x(t)=t+o((\log t)^2/\log\log t)$를 만족하면 그 궤도가 속한 회전 집합의 모든 위상에 고정 기록표가 생긴다. [추적 가능한 경로의 출발](all_bases/notes/comparison/TrackedLaunches.md)에서는 오차를 조금 더 제한해 전형적인 초기값까지 확장한다. 특히 첫 계수가 두 단위 차이로 중간값 없이 나뉜 경우, 모든 회전 집합이 활성이고 최솟값을 갖는 곳 하나에서만 이 추적 경로를 찾아도 제약 순위가 순환 길이보다 작아진다. **그 경로의 일반적 존재는 미해결**이다. [검산](all_bases/notes/comparison/verify_aligned_records.py)은 부호 해제·구간별 기록·차수 이동의 항등식을 대조한다.

### 하나의 이동량에서 여러 행을 합치는 구간

[한 이동량의 선형 구간](all_bases/notes/rivers/LinearRows.md)은 충분히 큰 진법에서 $P=b^h$, $d=P-(b-1)h-A$로 놓는다. 각 행의 기준점 $iP$ 양쪽으로 폭이 $P$에 비례하는 구간을 잡고, 행 번호만큼 걸음 수를 보정한다. 그러면 이 구간들에 속하는 비영 라벨의 두 점은 보정한 위상이 같을 때 정해 둔 시각에 만난다. [두 번의 행 반복](all_bases/notes/rivers/WideLinearRows.md)을 이용하면 한쪽 폭을 $0.18P$ 이상으로 넓힐 수 있고, 순환 길이가 $b^{3/4}$ 이상이면 이 폭의 비율이 진법이 커질 때 1로 간다.

[연속된 행에서 깊이를 줄이는 방법](all_bases/notes/rivers/SuccessiveRows.md)에서는 첫 행 반복 뒤에 지나갈 수 있는 더 작은 칸 수를 정수로 세고, 다음 반복 때마다 이 상계를 줄인다. 순환 길이가 $b^{3/4}$ 이상일 때는 법 $b-1$의 이동량 나머지 중 $O(b\log\log b/\log b)$개를 제외한 각 나머지에서, 한 이동량으로 폭이 행 길이에 비례하는 구간들을 합칠 수 있다. 폭은 계수에 따라 달라지고 행 번호에 따른 위상 보정은 여전히 필요하다. [검산](all_bases/notes/rivers/verify_successive_rows.py)은 작은 칸 단위의 접두부 계산과 반복 횟수를 확인한다.

[한 행에서 빠지는 비율의 거듭제곱 상계](all_bases/notes/rivers/PowerRows.md)는 순환 길이가 $b^{1/2+\delta}$ 이상이고 $0<\gamma<\min(\delta,1/4)$일 때, 한 이동량으로 각 행의 $1-b^{-\gamma}$ 이상을 덮는다. 앞부분에서 위치가 잘 변하지 않아도 매 구간 계수가 한 단위씩 떨어진다. [속도 오차](all_bases/notes/comparison/TightSpeed.md)와 두 자리 빌림을 함께 써서 그동안 잃는 거리를 제어하고, 계수가 충분히 떨어진 뒤에는 남은 깊이를 줄인다. 행 번호로 보정한 위상이 같은 점들은 지정한 시각에 만나며, 서로 다른 보정 위상의 합류는 여전히 필요하다. [검산](all_bases/notes/rivers/verify_power_rows.py)은 두 자리 빌림과 반복 때의 시계, 마지막 이동을 확인한다.

[연속한 자릿수에서 합류 검사를 피하는 점들](all_bases/notes/rivers/RowTuples.md)은 같은 출구 집합에서 뽑은 $q$개 점에 거듭제곱별 행 검사를 동시에 적용한다. 긴 순환에서 후보 튜플 개수의 지수는 $q$보다 $(1-o_b(1))\log(\ell^q/(\ell)_q)/(2\log b)$ 이상 작다. 여기서 $(\ell)_q$는 서로 다르게 고르는 순서 있는 경우의 수다. 원점 근처에 이미 모든 위상이 있으면 다른 한 점에 허용되는 자릿수도 제한된다. 실제 출구 분포를 가정하지 않으며, 후보군만으로 합류를 결론 내릴 수는 없다. [검산](all_bases/notes/rivers/verify_row_tuples.py)은 두 자릿수에서의 충돌과 서로 다른 값의 개수, 위상이 고정된 경우의 접두부 상계를 확인한다.

[두 구간을 잇는 합류](all_bases/notes/rivers/GapRows.md)는 위 $01$의 예외를 실제 궤도 안에서 없앤다. 첫 구간에서 행을 한 번 반복하면 위상 순서가 한 칸 더 돌아가므로 다음 구간의 같은 자리에서 직전 비트가 반드시 1이다. 따라서 인접한 두 계수가 모두 위상 간격 안에 있으면 두 구간의 끝에서 같은 보정 위상끼리 합쳐진다. 한 구간만 쓸 때도 특정 높이 나머지에서 두 걸음으로 합칠 수 있다. [정수 검산](all_bases/notes/comparison/verify_two_states.py)은 통과 시각과 초과량, 물리적 좌표와 후속 자리올림을 확인한다.

[반원 경계 아래의 마지막 위상을 이용한 개수 상계](all_bases/notes/rivers/PhaseEdgeCount.md)는 정규화한 음의 위상 중 $1/2$보다 작은 최댓값을 $\lambda$로 놓고, 앞서 쓰던 $U-1/2$를 그보다 작거나 같은 $U+\lambda-1$로 줄인다. $U+\lambda=1$인 고정 순환에서는 충분히 큰 진법에서 해당 라벨의 합류류가 적어도 하나이고 많아도 $\ell$개라는 정수 상계를 얻는다. 예를 들어 음의 위상이 $2^i/(2^\ell-1)$의 순환이면 $4\le\ell\le7$일 때 적용된다. 표가 모든 입력을 덮는다는 가정을 쓰지 않는다. [검산](all_bases/notes/comparison/verify_two_states.py)은 위상 간격 조건과 공간 평행이동을 확인한다.

[모든 유계 길이 순환의 출구 수](all_bases/notes/rivers/FrontCount.md)는 위의 $U+\lambda=1$ 조건을 없앤다. **순환 길이의 상한을 먼저 고정하면 충분히 큰 모든 진법에서 해당 라벨의 합류류 수는 $\ell$ 이하이다.** $0<\gamma<1$을 고정하고 $e\le k^\gamma$로 제한하면 충분히 큰 $k$에서 전체 첫 출구 수에도 같은 정수 상계가 성립한다. 상계와 하계에서 모두 $\Xi$를 사용해 예외가 생기는 구간의 상대적 폭을 임의로 작게 만든다. [검산](all_bases/notes/comparison/verify_rotation_step.py)은 양쪽 여유와 평행이동을 확인한다. 진법의 명시적인 하한은 주지 않으며 $\ell$개를 한 개로 줄이는 문제는 남는다.

[예외 위치의 상대오차](all_bases/notes/rivers/RelativeFront.md)는 $\log_b q$가 1에 가까울 때도 시작 깊이의 비율을 $(\Xi+\Lambda+o(1))(1-\log_b q)$로 좁힌다. 계수 구간의 아래쪽 여유를 $(\log b)^{-5/12}$로 줄이고, 위쪽에는 작은 상수를 고정해 두었다. 이 추정은 필요한 네 번째와 세 번째 블록에서 모든 순환 길이에 적용된다. 조건은 음의 안정 순환에서 원점까지의 평균 원주 거리가 0에서 떨어져 있는 것이다.

[조화수 경계와 예외 구간](all_bases/notes/rivers/HarmonicRuns.md)은 $K=(\Xi+\Lambda)b/\log b$일 때, 계수의 증가량·초기 깊이·통과 시각을 같은 수의 칸으로 제한하는 검사에서 경계가 $(2/3+o(1))K$임을 보인다. 극한 경로가 속도 1의 직선을 넘어서는 첫 계수 증가량은 $(1+o(1))K$다. 예외 블록 $j$의 첫 반복 전 시각 $uQ$에서 $z=(j-u)/K$가 0과 1 사이의 양 끝에서 떨어져 있으면 깊이를 $KQ$로 나눈 값은 $1+H_k-(k+1)z+o(1)$이다. 여기서 $1/(k+1)\le z\le1/k$이고 $H_k$는 조화수다. 같은 강에서 연속한 두 칸의 정수 단위 차이까지 결정하는 정밀도는 아니다.

[블록 전체의 반복 횟수와 첫 출구](all_bases/notes/rivers/HarmonicHolds.md)는 $z=j/K=H_k+\lambda/(k+1)$일 때를 다룬다. $\lambda$가 0과 1에서 떨어진 경우, 깊이 $o(KQ)$의 입구는 $P+k$걸음에 $P^2$를 넘고 깊이가 $KQ$보다 훨씬 큰 입구는 한 걸음 더 걸린다. 두 경우 모두 출구 초과량은 $(z-\lambda+o(1))KQ$다. 중간 입구의 두 걸음 수를 가르는 깊이도 하나의 식으로 주어진다. [검산](all_bases/notes/rivers/verify_harmonic_holds.py)은 조화수 사이의 위치가 보존되는 계산과 실제 반복 횟수·시계의 관계를 확인한다.

[정수 단위로 본 걸음 수](all_bases/notes/rivers/HarmonicSteps.md)는 위의 두 경우 사이에 남은 경계 입력도 포함한다. $j/K$가 한 조화수 구간 안쪽에 머무르는 동안 연속한 $N$개 블록을 건너는 총 걸음 수는 $N(P+k+1)$ 또는 그보다 한 걸음 적다. 짧게 건넌 다음에는 입구가 왼쪽에 머물러 더 이상 짧게 건널 수 없다. 아래쪽 계수에서 합류하지 못한 블록 내부에도 같은 논증을 한 자리 작은 눈금에 적용한다. $(j-u)/K$가 $(1/(k+1),1/k)$ 안쪽에 머무르는 동안 $Q$ 단위의 깊이 지수는 한 구간마다 $k+1$만큼 증가하며, 단 한 번만 $k$ 증가할 수 있다. [검산](all_bases/notes/rivers/verify_harmonic_steps.py)은 시계·부호·칸의 변환과 이 오차가 누적되지 않는 조건을 확인한다.

[한 자리를 제거하는 비교](all_bases/notes/rivers/GridDescent.md)에서는 음의 입력 구간을 한 자리 작은 눈금의 같은 구간에 옮긴다. 정수 격자에서 얻지 못하는 출력 수도 증가하지 않는다. 따라서 기존 평균 상계를 모든 충분히 큰 높이에서 쓸 수 있다. [경계 상태의 개수](all_bases/notes/rivers/SeparatingStates.md)는 이 방법이 바로 적용되지 않는 궤도가 작은 눈금의 서로 떨어진 네 위치를 지나야 한다는 점을 쓴다. 각 기록은 큰 눈금의 출력 최대 세 개에만 쓰일 수 있어 재귀의 계수가 $3/4$가 된다. 순환의 평균 거리 조건 아래에서 실제 블록 열의 전체 첫 출구 수도 모든 충분히 큰 높이에서 $o(K\ell)$이다. [검산](all_bases/notes/rivers/verify_grid_descent.py)은 두 단계 좌표 변환과 기록 수 계산을 다룬다.

[상수가 높이에 가까울 때의 첫 출구](all_bases/notes/rivers/LinearDrifts.md)는 같은 순환 조건에서 $d\le k-(b+2)\log_b k$인 모든 상수에 대해 $b^{k-1}$ 미만의 시작점들이 $b^k$에서 만드는 첫 출구를 $\ell+o(\ell/\log b)$개로 제한한다. 이 범위는 $k^\gamma$보다 넓다. $\ell=O(\log b)$이면 정수 상계가 $\ell$이다. 이 상계가 실제 합류류 수와 같을 때에는 $P=b^h$마다 $P+Dh+O_b(1)$ 미만에서 뽑은 같은 대표들이 $P-Dh-O_b(1)$까지의 호환되는 상수 모두에서 영구히 분리돼야 한다. [검산](all_bases/notes/rivers/verify_linear_drifts.py)은 접두부 길이와 작은 첫 출구 집합을 점검한다.

[전체 비영 순환의 격자 상계](all_bases/notes/rivers/UniformGrid.md)에서는 속도 $b$에 대한 여유를 $\beta=\Xi+\Lambda$에 비례하게 잡는다. 작은 격자에서 생기는 오차 $O(\ell/(\beta^2\log b))$는 $\beta$가 작아져도 $o(K\ell)$이다. 네 위치를 쓰는 재귀까지 적용하면 순환에 대한 분포 조건 없이 모든 충분히 큰 높이에서 실제 첫 출구 수의 상계를 얻는다.

[격자점으로 얻는 정확한 출력 집합](all_bases/notes/rivers/ExactGrid.md)은 이 오차항을 없앤다. 같은 계수로 중간 구간을 두 번 연속 지나는 위상 수는 회전 궤도 크기에 비해 높이 평균에서 작다. 계수를 높이마다 새로 골라도 성립한다. 반면 이 구간에 오래 남으려면 그 궤도의 위상을 전부 지나야 한다. 따라서 각 회전 궤도에서 임의로 큰 차수에 양 끝만으로 출력 전체를 얻으며, 차수를 낮추는 관계로 모든 충분히 큰 차수에 결론이 유지된다. 보조 점화식에서 한 칸의 같은 위상에 허용한 최소·최대 입력만 쓰면 된다. 실제 강에서는 계수와 회전 궤도가 바뀐다. [검산](all_bases/notes/rivers/verify_exact_grid.py)은 위상 복원과 기록 수 및 끝점 출력의 변화를 확인한다.

[이웃한 두 방문 기록](all_bases/notes/rivers/AdjacentVisits.md)을 함께 쓰면 물리 블록의 번호가 두 후보로 좁혀진다. 블록을 하나 건널 때 보정된 위상의 순환 길이를 $t=\ell/\gcd(\ell,1+(b-1)b^{h-1})$라 하자. 단 한 궤도라도 마지막 조기 통과표를 피하면, 지정된 같은 눈금에서 $\gg\sqrt{K\min(K,t)}$개의 서로 다른 값이 필요하다. $t=\ell$인 높이를 골라 쓸 수 있지만 현재 상계 $o(K\ell)$로 이 가능성을 배제할 수는 없다. [정수 검산](all_bases/notes/rivers/verify_adjacent_visits.py)은 번호, 위상, 순환별 개수의 관계를 점검한다.

[격자 출력의 전달](all_bases/notes/rivers/GridTransport.md)은 같은 계수에서 차수를 한 칸 내릴 때 출력 수가 안정되면, 그 출력 모두가 다음 계수에서도 구별됨을 보인다. 조화수 매개변수 $K=(\Xi+\Lambda)b/\log b$를 쓰면 반례가 있는 라벨은 $1.44K\le L\le1.47K$인 **모든** 정수에서 계수 $C+L$의 격자 비교가 충분히 큰 **모든** 차수에 걸쳐 $\gg\sqrt{K\min(K,\ell)}$개의 서로 다른 출력을 가져야 한다. 입력은 예측된 중심의 임의로 작은 고정 비율 안으로 제한할 수 있다. 주기가 유계이면 현재 상계는 $o(K)$여서 아직 모순은 아니다. [검산](all_bases/notes/rivers/verify_grid_transport.py)은 세 번째 셀까지의 좌표, 위상 이동과 순위 계산을 확인한다.

[조화수 구간마다 성립하는 격자 상계](all_bases/notes/rivers/HarmonicRanks.md)는 고정한 $k$에서 $H_k$와 $H_{k+1}$ 사이의 양 끝을 조금씩 제외하면 한 회전 궤도에서 가능한 출력 수가 $O(u/\beta^2)$임을 보인다. $u$는 그 궤도의 위상 수다. 다음 칸의 계수가 $k$만큼 높아지므로 같은 나머지의 계수들을 골라 합한다. [검산](all_bases/notes/rivers/verify_harmonic_ranks.py)은 여러 번 경계를 넘을 때 남는 시간과 위상 및 등차수열 합을 대조한다.

[한 차수에서의 연속 방문](all_bases/notes/rivers/RepeatedVisits.md)은 같은 계수를 반복할 때 생기는 예외를 각 차수에서 직접 센다. 연속한 두 기록은 계수 후보를 두 개까지 줄이며, 한 바퀴 이상을 지나는 기록열은 모든 위상을 거친다. $b/3$회 이상 반복해 위 구간에 진입했지만 아직 끝점 부근에 도달하지 않은 경우는 계수까지 함께 세어 $o(K)$개다. 정규화한 계수에서 자연수 역수 주변을 고정 폭만큼 빼면 상수 개이며 $u<c_\eta b$인 궤도에서는 경계를 포함해 없다. 여기서는 높이 평균을 취하지 않는다. [검산](all_bases/notes/rivers/verify_repeated_visits.py)은 기록에서 계수와 남은 걸음 수를 복원하고 위상별 개수를 대조한다.

[유한 차수의 격자 비교](all_bases/notes/rivers/FiniteGrid.md)는 격자에서 계수를 하나 더 올리는 계산을 유한 차수에 적용한다. 입력을 위상마다 따로 제한하면, 각 위상에서 입력이 걸친 격자 구간 수만큼만 끝점 후보를 세고 나머지 예외 쌍은 모든 위상을 합쳐 한 번만 센다. [검산](all_bases/notes/rivers/verify_finite_grid.py)은 서로 다른 세 좌표에서의 식과 위상별 개수 및 예외 합집합을 대조한다.

[계수 구간 전체의 출력 폭](all_bases/notes/rivers/CoefficientSweep.md)을 더한 결과, 충분히 큰 진법에서 $\ell\le c b/\log b$인 라벨의 모든 시작점이 합류한다는 손증명 후보를 얻었다. 고정된 수만큼 계수를 올리고 위치를 한 칸 옮기면, 가능한 높이 차이를 한정하는 정수 상계가 유한 차수의 모든 자리올림 비용을 감당한다. 이를 계수마다 더하면 위상별 출력 폭의 합이 작은 계수가 있으며, 격자 순위는 $O(\ell/\beta^2)$로 내려간다. [검산](all_bases/notes/rivers/verify_coefficient_sweep.py)은 이 비교와 망원합 및 순환 길이를 확인한다. 높은 차수로 올라가는 부분은 위의 손증명에 의존한다.

[모든 큰 거듭제곱에서의 출구](all_bases/notes/rivers/ProgrammedExits.md)는 같은 상계를 $e\le c_b\log_b^{(4)} k$에서 $b^k$의 최초 출구까지 확장한다. 여기서 위첨자 (4)는 로그를 네 번 취한다는 뜻이다. 판정 범위 안의 라벨에서 이동량을 고정하면 $X$ 이하의 모든 시작점이 $X+o(X)$인 같은 위치를 지나고, 첫 합류까지 양쪽 중 더 오래 걸리는 쪽의 최대 걸음 수는 $2X/((b-1)\log_b X)$에 점근한다. [검산](all_bases/notes/rivers/verify_programmed_exits.py)은 하위 블록과 출구 집합 포함관계를 대조한다.

[자릿수 합을 작게 유지하는 방법](all_bases/notes/rivers/SparseSteps.md)으로 길이가 고정된 목록에 서로 다른 $d$ 규모의 이동을 줄 때 필요한 자릿수를 $O(d)$로 줄였다. 한 입력의 자릿수 합을 유계로 유지하면 나머지 입력과의 차이가 $b$번마다 엄격히 증가한다. 각 차이가 나타나는 횟수를 제한하면 다른 입력의 평균 이동량이 한 걸음당 $(b-1)\log_b d/2+o(\log d)$임을 긴 구간에서 얻는다. [실제 궤도에 적용](all_bases/notes/rivers/ShortPrograms.md)하면 같은 첫 출구 상계가 $e\le c_b\log_b^{(3)} k$까지 커진다. 이동량을 고정하면 라벨별로 지정한 지점까지의 거리는 $O_{b,e}(X/(\log_b^{(3)} X)^{\delta_b})$ 이내다. [검산](all_bases/notes/rivers/verify_sparse_steps.py)은 부호별 점화식, 강제되는 걸음, 차이의 증가와 자릿수 구성을 확인한다. 라벨당 합류류의 상계 자체는 바뀌지 않는다.

[뺄셈을 넣은 보조식의 주기](all_bases/notes/rivers/StationaryCycles.md)를 정확히 구했다. $D=b-1$이고 안정된 위상 중 $D/2$보다 큰 최소값이 $r_*$이면 $x\mapsto x+s_b(x)-a$가 이 라벨에 주기를 가지는 첫 정수는 $L=b-r_*$다. 그때 주기는 하나이고, $a=L+1$의 충분히 큰 주기는 그 주기에 $b$의 거듭제곱을 더한 것이다. [거듭제곱에서 차례로 기다리기](all_bases/notes/rivers/PowerStops.md)에서는 이 주기로 한 입력만 붙잡고 다른 입력을 이동시켜, 주기 길이를 법으로 필요한 걸음 수 차이를 준다. [실제 합류에 적용](all_bases/notes/rivers/PowerPrograms.md)하면 필요한 곱수의 자릿수가 $O(\log d)$로 떨어진다. 앞의 첫 출구 상계가 $e\le(\log_b\log_b k)^{\delta_b}$까지 넓어지고, 고정 이동량에서 공통 방문 지점까지의 거리가 $X b^{-(\log_b^{(3)}X)^{\eta_b}}$ 이내가 된다. 두 지수는 진법마다 정한 양수다. [검산](all_bases/notes/rivers/verify_power_stops.py)은 주기 공식, 선택한 입력의 정지와 해제, 두 좌표계와 마지막 한 걸음을 검사한다. 뺄셈은 중간 계산에만 쓰고 실제 강의 이동량은 음이 아닌 한 정수로 유지한다.

[음의 자릿값을 하나 허용한 비교식](all_bases/notes/comparison/CenteredDigits.md)은 자릿값 $-1,0,\ldots,b-2$에서 자릿수 합 $\bar s$를 정의한다. $X(t+1)=X(t)+\bar s(X(t))+C+L-\bar s(t)$의 시각과 위치에서 같은 길이의 레퓨닛을 빼거나 더하면 위 격자의 연속 차수들이 정확히 연결된다. 어느 시각에서든 같은 시각에 만나면 같은 꼬리로 셀 때 꼬리 수는 이웃한 두 계수의 격자 순위 사이에 있다. 주기가 유계인 반례라면 한 정규화 위상에만도 $\gg_\ell\sqrt K$개의 다른 꼬리가 필요하다. [검산](all_bases/notes/comparison/verify_centered_digits.py)은 두 자리 체계의 양쪽 부호와 연속 차수에서의 좌표를 대조한다.

[거듭제곱에서 나타나는 복사본](all_bases/notes/comparison/PowerCopies.md)은 이 보조 점화식의 모든 고정 출발 궤도에서 보통 자릿수 합이 $s_b(t)\le\lfloor1.47K\rfloor-L$인 큰 시각마다 $X(t)=2t+O_b(1)$임을 보인다. $t$의 끝에 0이 많으면 시간에서 $t$, 위치에서 $2t$를 뺀 궤도는 계수가 $s_b(t)$만큼 높은 비교식과 긴 구간에서 정확히 일치한다. 위상이 같은 두 꼬리가 이 복사 과정에서 합쳐질 수 없다는 제약도 얻는다. [검산](all_bases/notes/comparison/verify_power_copies.py)은 여러 자리의 좌표 변화와 반복 및 구간 포함관계를 대조한다.

[뒤쪽 블록에서의 예외](all_bases/notes/rivers/LateEscape.md)는 합류류가 순환 길이 $\ell$보다 많으려면 어떤 일이 일어나야 하는지 다룬다. 위치에서 매번 $Q=P/b$를 빼고 시계는 $P$만큼 진행시키면 같은 계수 $a_0$의 비교가 반복된다. 이 비교가 좁은 구간에서 $b$에 비례하는 횟수만큼 서로 다른 입력을 거쳐 나와야 한다. $\ell\ge b^{3/4}$이면 마지막 블록 안에서 한 회전 궤도의 모든 위상이 조기 통과 기록을 가지면서 각 위상에 임의로 큰 실패 입력도 있어야 한다. [검산](all_bases/notes/rivers/verify_late_escape.py)은 좌표·시계·위상을 대조했다. 작은 수치 예는 첫 큰 블록 안에서 범위를 벗어났고 전체 예외열을 재현한 사례는 없다.

[예외에 필요한 위상 수](all_bases/notes/rivers/ExceptionalPhases.md)는 $\ell$개보다 많은 합류류가 생기려면 적어도 $\log b$의 상수배만큼 많은 위상이 까다로운 경우에 속해야 함을 보인다. 해당 회전 궤도에서는 $c_r=d_r\le C-2$이고 모든 위상이 조기 통과와 임의로 큰 실패 입력을 함께 허용한다. $\ell>b/2$이면 최소 회전 궤도가 네 개 이하라 필요한 위상 수도 $b/8$개를 넘는다. [정수 검산](all_bases/notes/rivers/verify_exceptional_phases.py)은 순환 길이와 두 층의 계수·시간 부등식을 확인한다.

[순환 길이 상계](all_bases/notes/rivers/PeriodBound.md)는 이보다 더 나아가 모든 충분히 큰 진법에서 한 라벨의 합류류가 그 순환 길이 $\ell$을 넘지 못함을 보인다. 앞의 경로에서 두 번째 층으로 넘겼던 예외를 속도 $b$의 첫 번째 층에서 다시 센다. 한 회전 궤도에 위상이 많으면 $j$를 서로 다른 작은 거듭제곱 크기로 잡는다. 그러면 다음 블록에서 필요한 위치들이 서로 떨어져, 직전의 한 기록을 이들에 중복해서 쓸 수 없다. [정수 검산](all_bases/notes/rivers/verify_period_bound.py)은 물리적 합류 직전과 직후의 시계, 위치 이동과 위상 수를 대조한다.

[모든 순환의 조기 통과표](all_bases/notes/rivers/DenseTables.md)에서는 $s=(\log\log b/\log b)^{1/3}$일 때 $C$부터 $C+\lfloor b^{1-0.026s}\rfloor$까지의 표가 동시에 모든 입구를 처리함을 보인다. 라벨마다 실패할 수 있는 높이의 상밀도는 $O(s/\log\log b)$다. 긴 순환에서 같은 마지막 기록을 너무 많이 쓰려면 위상 회전이 짧은 주기에 매우 가까워야 한다. 그런데 그 경우 서로 다른 통과 시간에 필요한 위치 수가 부족하다. [정수 검산](all_bases/notes/rivers/verify_dense_tables.py)은 기록의 위상식과 회전의 이동량을 확인한다. 이로써 [타일 정리](all_bases/notes/rivers/TileRanks.md)의 가정이 모든 충분히 큰 진법에서 충족된다. **순환 길이의 약수인 것은 제약 최소 순위 $r_*$**이고, 실제 합류류 수는 이 순위 이하이다. 첫 출구 상계도 $e\le k^{1-s}$에서 $\ell$이 된다.

[기울기가 다른 두 구간](all_bases/notes/rivers/TwoSlopes.md)을 함께 쓰면 위 결과에서 동시에 검사하는 계수를 $C$부터 $C+\lfloor0.40K\rfloor$까지 늘릴 수 있다. $\epsilon=\exp(-(\log\log b)^{3/2})$로 두면 한 라벨에서 이들 중 하나라도 실패하는 높이의 상밀도는 $O(\epsilon\log b)$ 이하다. 긴 순환에서 실패가 일어나면 같은 궤도의 끝 깊이가 기울기 $-2$와 $-3$인 두 직선 근처를 지나므로, 마지막 기록을 반복해서 쓸 수 있는 횟수가 제한된다. $0\le e\le k^{1-\sqrt\epsilon}$에서 모든 충분히 큰 $b^k$의 첫 출구는 전체 $m$개 이하다. 합류를 지정한 희소한 높이들까지 표가 성공한다는 결론은 아직 없다. [검산](all_bases/notes/rivers/verify_two_slopes.py)은 두 회전의 보폭과 위상식을 대조한다.

[여러 입구의 공통 색칠](all_bases/notes/rivers/SharedColors.md)은 자연 출구의 지수 범위를 $k\le b^{a^q}$로 잡고, 큰 정수 $q$에서 안정되는 순위를 $r^\dagger$라 쓴다. $N_e(\mathcal R)\le r_*\le r^\dagger\le\ell$이며 $r^\dagger\mid\ell$이다. 같은 이동량에서 여러 입구의 대표들을 함께 색칠해야 하므로, 앞 입구와 뒷입구에서 따로 성립할 수 있는 색칠도 배제할 수 있다. $n$이 커지는 한 수열에서 $p\le n$ 중 $o(n)$개를 빼면 가능한 모든 국소 시험에 같은 타일을 쓴다. [검산](all_bases/notes/rivers/verify_shared_colors.py)은 복제와 색칠 조건을 검사한다.

[드문 시험의 공통 색칠](all_bases/notes/rivers/SparseColors.md)은 충분히 큰 **모든** $n$에서 $[n,b^n]$의 지수를 상수 개만 제외하고, 크기 $r_*$ 이상의 타일을 포함관계에 따라 증가하도록 고를 수 있음을 보인다. 각 타일은 해당 지수의 모든 입구 시험을 만족한다. 타일의 변경은 $\ell-r_*$번 이하다. 따라서 각 소수 거듭제곱 차수의 충돌이 비율 간격이 유계인 지수열에서 발생하기만 해도 합류가 따른다. 필요한 충돌의 존재는 미해결이다. [검산](all_bases/notes/rivers/verify_sparse_colors.py)은 구간을 자르는 논증과 예외 개수 및 차수 판정을 다룬다.

[원분다항식과 위상차](all_bases/notes/rivers/CyclotomicRanks.md)는 [Hu 외의 12월 22일 논문](https://arxiv.org/html/2609.14026v2)과 [Prajapati의 독립 증명](https://arxiv.org/html/2609.22280v1)에 나오는 코븐–마이어로위츠 조건 T2를 각 색의 타일링 보완집합에 적용한다. 한 소수의 서로 다른 거듭제곱을 가법 차수로 가진 위상차가 각각 양의 하밀도로 합쳐지면 그 개수만큼 $r^\dagger$의 상계에서 해당 소인수를 뺀다. 예컨대 주기 12에서는 차이 6, 3, 4가 충분하다. [타일링 검산](all_bases/notes/rivers/verify_cyclotomic_ranks.py)은 합류 시험에 필요한 원분 조건을 확인한다. 필요한 차수들이 실제로 충분히 자주 나오는지는 미해결이다.

[관측한 나머지와 위상 정보](all_bases/notes/rivers/PhaseProbes.md)는 법 $d$만 알고 색을 맞힐 수 있는 최대 비율을 정한다. 절반을 넘기려면 타일에 지정된 모든 소수 거듭제곱이 $d$를 나누어야 한다. [산술 텐서 기하학의 부록 A](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6991-L7044)를 적용하면 여러 법에서의 관측을 둘로 자른 행렬의 계수는 양쪽 최소공배수의 최대공약수다. 동기화된 위상 회전만 쓸 때는 이 값이 항상 $\ell$이므로 위상을 구분하는 정보가 그대로 보존된다. [검산](all_bases/notes/rivers/verify_phase_probes.py)은 유한 타일과 서로 다른 체에서의 행렬 계수를 비교한다.

[조기 통과표의 위상 순서](all_bases/notes/rivers/TableRows.md)에서는 $C+1$ 블록의 중간에서 행을 시작한다. $C$ 블록을 나올 때까지 정확히 $2P+1-\lceil P/5\rceil-j$걸음이므로 입력의 위상차가 보존된다. 다음 자리올림에서 한 걸음이 달라지는 위상을 읽으면 이 변화를 두 입구의 공통 색칠에 대입할 수 있다. [유한 예시](all_bases/notes/rivers/verify_table_rows.py)는 두 종류의 입구와 위상 순서를 검사한다.

[같은 표로 연속 귀환](all_bases/notes/rivers/RowChains.md)은 하나의 이동량에서 $N+1$개의 입구를 연결한다. $N=\lfloor b^{1-0.008s}\rfloor$이고 $s=(\log\log b/\log b)^{1/3}$이다. 충분히 큰 진법에서는 양의 하밀도를 갖는 지수에서 모든 전이가 존재한다. 자리올림 뒤 두 입구의 위상을 행에 맞게 보정하면 블록마다 $P+1$씩 전진한다. 계수 $c_i+1$의 정해진 입력 처리와 실패 계수에서의 속도 조건이 추가로 성립하면, 귀환 사상들은 하나의 단조 함수 $f$로부터 $i\mapsto f(i)+DP+t$로 주어지며 $t$는 한 번에 하나씩 줄어든다. 임계 속도가 $1/b$일 때의 한 걸음 보정도 포함한다. [검산](all_bases/notes/rivers/verify_row_chains.py)은 여러 블록에 걸친 시계와 실제 걸음 수 및 순환 위상의 식을 대조한다.

[한 구간만 달라지는 귀환](all_bases/notes/rivers/IntervalReturns.md)은 연속 귀환식의 보정이 한 원호에서만 한 칸 다를 때 적용된다. 귀환이 $2\ell$번 이상이면 한 색의 크기 $\ell/r^\dagger$는 비자명한 경우 짧은 쪽 원호 길이 $d$에 대해 $d(d+3)/2$보다 커야 한다. 색이 같아야 하는 변들이 삼각수만큼 이동하기 때문이다. $\ell$이 2의 거듭제곱이면 모든 변이 덮여 합류가 따른다. 주기 6은 한 칸짜리 보정만으로는 부족한 예다. [검산](all_bases/notes/rivers/verify_interval_returns.py)은 작은 순환의 모든 타일 색칠과 전이의 직접 계산을 대조한다.

[모든 라벨의 출구 수](all_bases/notes/rivers/AllLinearDrifts.md)는 $d\le k-(b+1)\log_b k-6b$에서 비영 순환별로 $\ell+o(\beta\ell/\log b)$개 이하이고 영 순환에서는 하나다. 전부 합하면 $m+o(m/\log b)$개 이하다. 이 범위는 $d\le k^\gamma$에서 얻었던 $m+O_\gamma(1)$보다 넓고 오차도 크다. [유한 검산](all_bases/notes/rivers/verify_uniform_grid.py)은 격자의 허용량과 접두부 길이를 확인한다.

[첫 출구의 초과분 두 개](all_bases/notes/rivers/TwoExtra.md)에서는 같은 이동량 범위에서 한 라벨당 $\ell+\lfloor5\ell/(2b)\rfloor$개, 전체로는 $m+\lfloor5m/(2b)\rfloor$개 이하로 줄였다. 통과 시간의 정밀한 상계를 쓰면 한 방문 기록이 쓰일 수 있는 블록 수가 줄어든다. 여기에 블록 길이의 선택 범위를 늘리면 초과분은 모든 진법에서 두 개 이하, 홀수 진법에서 하나 이하, $b\equiv1\bmod4$일 때는 0이다. 충분히 큰 진법과 충분히 높은 거듭제곱에 대한 결론이다. [검산](all_bases/notes/rivers/verify_two_extra.py)은 한 기록의 중복과 블록 길이의 개수 및 정수 합을 대조한다.

[자리올림을 앞당긴 첫 출구 상계](all_bases/notes/rivers/EarlyCuts.md)에서는 이 초과분을 없앴다. 마지막 블록까지 기다리지 않고 그 전에 자리올림을 넣는다. 이미 표를 통과한 경로는 다음 구간의 0번 행에 들어온다. 네 블록을 더 가도 표를 피하는 경로는 통과 시간의 상계와 하계에 따라 1번 행 근처에 들어온다. 두 경우 사이에서 벗어나는 위치는 같은 경로당 최대 일곱 곳이고, 구분할 경로의 수가 가능한 위치 수보다 작다. 각 높이에서 긴 라벨 전체에 쓸 위치를 동시에 고를 수 있다. 이로써 같은 이동량 범위에서 라벨당 첫 출구는 $\ell$개 이하, 전체는 $m$개 이하다. 라벨당 한 개로 줄이는 일은 남는다. [검산](all_bases/notes/rivers/verify_early_cuts.py)은 복귀 패턴과 자리올림 전후의 실제 궤도 및 위상을 대조한다.

[실제 방문 구간](all_bases/notes/rivers/QuadraticWindows.md)은 고정한 외부 상수 $e$에서 $X$ 이하의 모든 궤도가 위 개수만큼의 지점 중 하나를 방문할 때까지 필요한 위치의 범위다. 충분히 큰 진법에서 $X$ 바로 뒤로 $O_{b,e}(X^{1-1/b}(\log X)^{1+1/b})$면 충분하다. 또 무한히 많은 자릿수 $N$에서 적어도 $c_{b,e}b^N/\sqrt N$개인 $N$자리 수 $X$에 대해서는 필요한 길이가 $(\log X)^2$와 같은 차수다. [직접 계산](all_bases/notes/rivers/verify_quadratic_windows.py)으로 실제 궤도의 행 이동과 자릿수 식을 대조한다.

[같은 계수의 연속 비교](all_bases/notes/rivers/RepeatedCells.md)에서는 마감 때 높이 $B$를 빼고 같은 규칙을 다시 쓴다. 중간에서 오래 머문 뒤 비로소 위쪽으로 나가는 경로는 지나온 상태가 모두 다르다. $b/3$회 이상 반복하면 계수와 반복 길이를 합쳐서도 예외 쌍의 평균 개수는 $O(\ell/\log b)$다. [더 작은 눈금에서의 출구](all_bases/notes/rivers/HarmonicGrid.md)는 위의 조화수 구간과 입력 조건 아래 이 계산을 실제 강에 적용한다. 첫 출구는 마지막 반복의 시계가 정하는 이웃한 두 $Q=P/b$ 배수 근처에 모인다. 작은 눈금의 행 검사에 들지 않는 출구와 처음부터 분리 경계에 걸린 입력은 구별해야 한다. [검산](all_bases/notes/rivers/verify_repeated_cells.py)은 시계를 멈추지 않는 비교의 부호식과 실제 위치를 대조한다.

[같은 계수의 유한 구간 합산](all_bases/notes/rivers/FiniteRepeated.md)에서는 $\beta=\Xi+\Lambda$로 쓴다. 계수와 끝값의 예외 쌍 개수를 임의의 유한 차수 $T$까지 더하면 $O(T\ell/\beta^2)+C_*$ 이하이다. 기록이 사라지는 차수 $\ell$개 이하는 합에서 빼고, $C_*$에 필요한 거듭제곱 탑 높이는 진법에 무관하다. [검산](all_bases/notes/rivers/verify_finite_repeated.py)은 여러 종료 시각에 걸친 결손의 계산과 성분별 비용을 확인한다.

[모든 큰 진법의 합류류 수](all_bases/notes/rivers/AllRadixCount.md)는 위 추정으로 **진법을 가리지 않고 $\sup_e N_e\le(1+o(1))m$** 을 얻는다. 고정한 $0<\gamma<1$에 대해 $e\le k^\gamma$인 전체 첫 출구 수도 충분히 큰 $k$에서 같은 상계를 갖는다. 순환마다 필요한 조건을 만족하지 않는 부분은 전체 위상 중 차지하는 비율과 알려진 거친 상계를 함께 사용해 처리한다. $m$은 $b-1$의 홀수 부분이다. 목표인 두 배 순환의 개수와는 여전히 차이가 있다. [검산](all_bases/notes/rivers/verify_relative_front.py)은 오차의 크기와 중심이 달라지는 구간의 개수 계산을 점검한다.

[위상 수를 넘는 부분의 상계](all_bases/notes/rivers/LogarithmicCount.md)는 복구에 필요한 자리 수를 줄인 결과를 이전 기록의 개수에 적용한다. 각 라벨에서 합류류 수가 순환 길이 $\ell$을 초과하는 양만 더해도 모든 큰 진법에서 $o(m/\log b)$이다. 충분히 높은 첫 출구의 개수에도 같은 결론이 적용된다. 특히 순환 길이가 상수배의 $(\log b)^{1/5}$ 이하이면 두 개수 모두 $\ell$ 이하이다. 정수 상계가 적용되는 순환 길이가 진법과 함께 커진다.

[마지막 통과표의 동시 적용](all_bases/notes/rivers/SimultaneousCoverage.md)은 고정된 순환 길이에 대해, 충분히 큰 모든 진법에서 임계 계수 차이에 관한 가정 없이도 적용 가능한 높이의 하밀도가 1에 가까워짐을 보인다. 특히 길이가 $c(\log b)^{2/15}(\log\log b)^{1/15}$ 이하인 순환은 충분히 작은 절대상수 $c>0$에 대해 하밀도 $1/2$를 확보한다. 이 범위에서는 제한된 최소 출구 수의 약수 조건과 통과 시차 그래프를 바로 쓸 수 있다. 길이 2에서 반례가 있다면 검토하는 모든 표에서 두 위상의 선행 걸음 수가 같아야 한다.

[반복이 남는 짧은 시간 구간](all_bases/notes/rivers/ResetWindows.md)은 첫 번째 계수에서 이미 충분한 기록 손실이 발생하거나, 두 번째 계수에서 지연이 $3P/b^2$보다 작아야 한다는 양자택일을 준다. 후자의 직전 구간에서 깊이가 언제부터 $P$에 가까워져야 하는지도 구했다. [검산](all_bases/notes/rivers/verify_coverage.py)은 시간 좌표와 두 계수의 이동, 서로 다른 순환 묶음의 개수를 확인한다.

[상계만큼의 합류류가 실제로 있을 때](all_bases/notes/rivers/SaturatedRanks.md)는 첫 출구 수의 상계를 달성한 반례가 하나라도 있으면 그보다 큰 모든 이동량에서 같은 수의 합류류가 영구히 남는다는 결과다. 충분히 큰 진법에서 길이 2인 순환은 다음 문제와 동치가 된다. 정해진 수열의 이동량 $d_p$에서 $0\le x<m$ 중 해당 순환에 속한 두 점을 골라, 임의로 큰 $p$에서 이 두 점이 만나는지 보이면 된다. 지금은 동치까지이며 한 번의 유한 합류만으로는 충분하지 않다. [검산](all_bases/notes/rivers/verify_saturation.py)은 두 경계의 출구와 접두부 평행이동을 직접 비교한다.

[같은 통과표에 여러 자리올림 적용](all_bases/notes/rivers/PhaseRouteCuts.md)은 계수가 한 단위씩 낮아지는 구간을 원하는 곳에서 끊고, 그다음 행 길이를 $b^{h-t}$로 선택한다. 매번 같은 자연 출구 수 $R(h,3b^h)$에 상계를 주므로 한 선택에서만 보정 위상이 같아져도 효과가 있다.

[첫 임계 계수의 최댓값과 최솟값](all_bases/notes/rivers/PhaseRouteGap.md)은 **그 차이가 3 이상**이면 유계 길이 순환에서 합류류 수가 순환 길이의 가장 큰 진약수 이하임을 보인다. 높은 계수에서 낮은 계수로 한 칸씩 이동하며 위상이 이웃한 두 출구 $x,y$에 새 이동량 $d=y-x-s_b(x)$를 적용한다. 간격이 충분히 크면 한 걸음에 만나므로, 출구 하나가 작으면 나머지도 모두 작아야 한다. 최댓값과 최솟값이 이웃한다는 조건은 필요 없다. 특히 충분히 큰 짝수 진법에서 길이 2인 순환에 반례가 있으려면 두 회전 묶음의 첫 계수 차이가 2 이하여야 한다. [정수 검산](all_bases/notes/rivers/verify_phase_route.py)은 직접 이동과 위상 보정, 순환에 따른 상계 전파를 확인한다.

[움직이는 구간의 실패 기록](all_bases/notes/rivers/MovingDeficits.md)은 위 결론을 강화한다. $c_i+1$에서 마감까지 모자란 양이 $V$ 이하인 기록은 큰 차수 전체를 합쳐도 $O_b(1+\log V)$종류뿐이다. 따라서 $Dh+O_b(\log h)$인 출구가 필요하다면 거의 모든 차수에서 실제로 일찍 통과했어야 한다. 이 사실로 첫 계수 차이가 **1**이거나, 차이가 **2이면서 중간값도 나타나면** 역시 합류류 수가 가장 큰 진약수 이하로 내려간다. 충분히 큰 진법의 유계 소수 길이 순환에서는 이 조건이면 모든 이동량에 대해 한 합류류다. 길이 2에서 남는 두 경우는 첫 계수가 같거나 정확히 2 차이가 나는 경우다. [정수 검산](all_bases/notes/rivers/verify_moving_deficits.py)은 작은 눈금으로의 투영, 움직이는 구간의 개수와 순환의 직전 궤도 선택을 점검한다.

[거듭제곱 부근에 남는 오차](all_bases/notes/rivers/PowerDeficits.md)는 $c_i+1$의 마감 기록에서 앞자리를 반복해서 지운다. 작은 예외 집합을 빼면 마감 높이가 작거나, 모자란 거리가 $b^{h-t}+O_b(h)$이거나, 그 거리가 지정한 작은 비율 아래에 들어간다. [빠진 중간 계수](all_bases/notes/rivers/MissingMiddle.md)에서는 순환 길이가 유계이고 $b$의 거듭제곱을 나누면 두 번째 경우를 더 작은 행에서 배제할 수 있다. 첫 계수 차이가 정확히 2인 채 최대 순위가 유지되려면 거의 모든 차수에서 모든 위상이 동시에 한 칸 밀려야 한다. 여기서 예외 상밀도가 0으로 가는 극한은 $b\to\infty$이다. [정수 검산](all_bases/notes/rivers/verify_power_deficits.py)은 마감 기록의 보존과 위상 보정을 다룬다.

[작은 행 실험을 같은 높은 차수에 배치하기](all_bases/notes/rivers/PhaseRouteSampling.md)에서는 접두부가 바뀌는 지점을 정해 둔 실험들을 함께 쓴다. 한 계수의 표가 양의 하밀도로 모든 자연 입구를 덮을 때, $[n,b^n]$ 안의 충분히 많은 서로 다른 차수에서 만나는 위상차는 큰 출구 집합에서 어느 회전으로도 나타날 수 없다. 따라서 순환 길이만큼 합류류가 남는다면, 정해진 범위의 실험에서 두 위상이 만나는 차수는 $X$까지 $O_b(1+\log_b^*X)$개 이하다. 필요한 작은 실험의 출현을 증명하는 단계는 열려 있다. [검산](all_bases/notes/rivers/verify_phase_route_sampling.py)은 유한 합류와 여러 자릿수 구간을 함께 고르는 계산을 다룬다.

[같은 선행 시간의 자릿수 제약](all_bases/notes/rivers/PhaseRouteInverse.md)은 표의 마지막 입력을 역순으로 복원한다. 모든 선행 시간이 $\tau$로 같으면 $A+s_b(\tau)-1\ge D$ 또는 $s_b(\tau)\ge D$가 필요하다. 주기 2에서는 $A+s_b(\tau)-1>11D/6-2$가 필요하다. 따라서 이 범위에서 벗어나는 기록이 덮개가 확보된 표에 하나라도 있으면 주기 2의 합류를 얻는다. 그러한 기록이 항상 존재하는지는 열려 있다. [검산](all_bases/notes/rivers/verify_phase_route_inverse.py)은 바닥함수의 역상이 비는 지점을 확인한다.

[연속 예외 구간의 깊이 보정](all_bases/notes/rivers/NormalizedRuns.md)은 예외 경로마다 한 블록만 세던 방식을 바꾼다. $Q=b^{h-1}$로 두고 블록 $j$의 끝 깊이 $w_j$에 $jQ$를 더한다. 이 보정값이 같은 두 블록은 번호 차이가 2 이하다. 다음 블록의 점화식이 첫 반복 전까지 정확히 평행하게 움직이고 그때 뒤쪽도 한 칸 이내에 목표를 넘기 때문이다. 서로 다른 종료 시점에서 생기는 보정값을 한꺼번에 세면 도착 위치의 평균 개수가 $O(\ell/\omega^3)$까지 줄어든다.

[위상 수를 넘는 양의 절대상계](all_bases/notes/rivers/ConstantExcess.md)는 이를 이용해 **모든 충분히 큰 진법에서 전체 합류류 수가 $m+O(1)$ 이하**임을 보인다. 각 라벨에서 순환 길이를 초과한 부분만 합쳐도 $O(m/b)$이다. 충분히 작은 절대상수 $c>0$에 대해 길이 $cb$ 이하인 모든 순환에서는 합류류가 그 길이 이하이다. 정수값 상계를 얻은 것이며, 순환 하나당 한 합류류라는 결론은 별도다. [검산](all_bases/notes/rivers/verify_normalized_runs.py)은 보정값, 통과 시계와 종료 시점의 합집합을 확인한다.

[모든 비영 순환의 단일 이동량 합류 구간](all_bases/notes/rivers/FrontRows.md)은 순환 길이 가정을 없앤다. 임의로 작은 $\epsilon>0$을 먼저 고정하면 충분히 큰 진법의 각 비영 라벨에서 한 이동량으로 각 행의 $(1-3\epsilon-1/b)$ 이상을 덮는 합류 검사가 가능하다. 별도로 전체 이동량 나머지 중 $(1-4\epsilon)b-1$개 이상에 양의 비율의 폭을 얻는다. 전체 궤도가 이 구간에 들어온다는 보장은 없고 합류의 충분조건에는 행 번호를 반영한 위상 일치가 필요하다. [검산](all_bases/notes/comparison/verify_signed_front.py)은 마지막 자리의 부등식과 반복 뒤의 시계, 위상이 같은 두 미달값의 합류를 다룬다.

[행 안에서 시간 보정의 경계 옮기기](all_bases/notes/rivers/SplitRows.md)는 고정된 외부 이동량에서 접두부가 한 번 바뀌는 위치를 사용한다. 각 행에서 비율 $c$를 기준으로 왼쪽은 행 번호 $j$, 오른쪽은 $j+1$로 보정한다. 중간 폭 $2\epsilon P$를 제외하고 보정 위상이 같으면 같은 점을 방문한다. 같은 행에서 오른쪽 위상이 왼쪽의 두 배이면 왼쪽이 한 걸음을 더 써서 만난다. 접두부로 $c$를 고를 수 있지만 그때 앞서 출발한 궤도의 진입점도 달라진다. [정수 검사](all_bases/notes/rivers/verify_split_rows.py)는 두 부호의 갱신과 경계 통과 때의 걸음 수를 확인한다.

[행 내부의 이동과 합류 전 시간](all_bases/notes/rivers/PulseProfile.md)은 $P=b^h$, $Q=P/b$, $d=P-(b-1)h-A$, $c=A/b-\Xi$에서 출발 비율 $\lambda=x/P$의 효과를 구한다. 첫 $Q+1$걸음 동안 $(T_d^n(x)-nP)/P$의 극한은 $\lambda$에서 출발해 기울기 $-1$로 움직이다 멈추는 꼴이다. $0<c<1$에서 $\lambda<c$이면 첫 구간 끝까지 움직이고 $\lambda>c$이면 0에서 멈춘다. 경계와 양 끝에서 고정 비율만큼 떨어진 두 점이 서로 고정 비율만큼 벌어져 있을 때, 왼쪽 점이 $c$보다 작으면 양쪽 걸음 수를 다르게 해도 $\lfloor b^{1/24}\rfloor(Q+1)$걸음까지 만날 수 없다. 둘 다 오른쪽이고 계수가 두 위상 경계에서 충분히 멀면 이 시간 내 합류는 최초 위상이 같은 것과 동치다. 이후의 합류는 열린 문제다. [검산](all_bases/notes/rivers/verify_pulse.py)은 정수 궤도와 좌표 변환을 대조한다.

[출구의 자릿수 제약](all_bases/notes/rivers/ExitDigits.md)은 $0<\gamma<1$을 고정하면 $a\le k^\gamma$에서 자연 출구 수 $R(a,k)$가 유계임을 보인다. 이 영역에서 실제로 서로 다른 출구들은 여러 자릿수 위치에서 위 구간 검사를 동시에 피해야 한다. 두 점을 자유롭게 고르면 모든 검사를 피하는 쌍은 $O(X^{2-\delta})$개뿐이다. 실제 출구가 그 드문 쌍으로만 이루어질 가능성은 남는다. [정수 검산](all_bases/notes/rivers/verify_linear_rows.py)은 행 번호, 반복 뒤의 시계 보정과 출구 집합의 포함 관계를 확인한다.

[0 라벨의 첫 출구](all_bases/notes/rivers/ZeroExit.md)는 이미 알려진 최종 합류에 위치 상계를 더한다. 충분히 큰 진법 $b$에서 모든 충분히 큰 정수 $k$와 $0\le e\le k-10b\lceil\log_b k\rceil$에 대해, $b^{k-1}$ 미만의 0 라벨 시작점들은 $b^k$ 미만에서 합류한다. $e$를 고정하면 $X$ 이하의 시작점들은 충분히 큰 $X$마다 $b^2 X$ 미만에서 만난다. [검산](all_bases/notes/rivers/verify_finite_speed_b.py)은 비교식의 자리올림, 부호와 마지막 위치를 다룬다. 시작 지수의 수치값은 정하지 않았다.

[전체 첫 출구 수](all_bases/notes/rivers/LinearExits.md)는 충분히 큰 진법에서 $0<\gamma<1$, $0\le e\le k^\gamma$일 때 $b^{k-1}$ 미만의 모든 허용된 시작점이 $b^k$를 처음 통과하는 서로 다른 위치를 $O(m/(1-\gamma))$개로 제한한다. $k$의 하한은 $b,\gamma$에 의존한다. 나중에 합류할 점도 따로 센다. 고정된 검사용 이동량 하나가 서로 다른 출구를 합칠 수 있는 예외의 수도, 지수적으로 긴 구간 전체에서 같은 차수로 제한된다.

[연속한 거듭제곱 사이의 사상](all_bases/notes/rivers/ExitStream.md)으로 각 단계의 출구를 추적할 수 있다. 현재 출구를 모두 표시하고, 표시한 것들이 각 라벨에서 하나씩만 남을 때마다 그 단계의 전체 출구를 다시 표시한다. 이 일이 무한히 자주 일어나는 조건은 해당 $b,e$에서의 추측과 동치다. 충분히 큰 $b$와 $e$를 각각 고정하면 합류류 대표를 내장한 판정 알고리즘은 존재한다. 모든 $b,e$에서 그 대표를 찾아내는 알고리즘이나 $\Pi^0_1$ 환원은 아직 없다. [검산](all_bases/notes/rivers/verify_exit_stream.py)은 작은 유한 영역에서 직접 계산과 대조한다.

### 출발과 합류에 같은 기한을 두면

[Willie Wong의 질문](https://mathoverflow.net/questions/385747/convergence-of-rivers-of-numbers/516539#516539)은 $1,\dots,N$에서 출발해 $N$ 이하에서 만나는 경우만 묶었을 때의 개수 $E(N)$를 다룬다. [Max Alekseyev의 추가 증명](https://mathoverflow.net/questions/385747/convergence-of-rivers-of-numbers/516545#516545)은 십진법에서 $E(N)\to\infty$임을 보였다. [마지막 기한의 정확한 공식](all_bases/notes/rivers/CutoffMaximum.md)에서는 모든 진법에서 $E(N)\le k$인 가장 큰 $N$을 $L_k$라 할 때 $L_0=0$, $L_k=L_{k-1}+1+b^{\lfloor(L_{k-1}+2)/(b-1)\rfloor}$임을 보인다. 이 지점에서는 정확히 마지막 $k$개 정수만 다음 걸음에 기한을 넘는다. [연속 구간의 최대 길이](all_bases/notes/rivers/ConsecutiveTerminals.md)를 제한한 경우에도 마지막 기한을 구했다. [직접 검산](all_bases/notes/rivers/verify_cutoff_maximum.py)은 유한한 궤도와 정수 분해식을 대조한다.

[기한 바로 다음의 서로 다른 방문점](all_bases/notes/rivers/FirstExitDensity.md)은 $N$까지의 모든 시작점이 $N$을 처음 넘을 때 어디에 도착하는지 센다. $t=\log_b^*X$라 하면 $N\ge X$에서 이 개수의 최솟값은 $(\rho_b+o(1))t$다. $\rho_b$는 $x+s_b(x)$ 꼴인 정수의 밀도이며 [Guaraldo의 공식](https://www.fq.math.ca/Scanned/16-5/guaraldo.pdf#page=2)의 겹침을 작은 정수들의 합으로 센다. 십진법에서 $\rho_{10}=0.9022222222119422\ldots$이다. [정수 검산](all_bases/notes/rivers/verify_first_exit_density.py)은 소수점 아래 38자리와 나머지별 식을 확인한다. 출발점을 $N$까지 전부 허용했으므로, 더 이른 구간에서 출발시킨 궤도들의 합류나 기한 없는 합류와는 다른 문제다.

[합류 기한에 필요한 추가 거리](all_bases/notes/rivers/CutoffDelay.md)는 출발점의 상한을 $M$, 합류 위치의 상한을 $M+w$로 나눈다. $t=\log_b^* M$이라 할 때 $w=o(t^2/\log t)$이면 모든 고정 진법에서 각 라벨의 개수는 여전히 무한대로 간다. 충분히 큰 고정 진법에서는 무한히 많은 $M$에서 $w=O_b(t^2)$만으로 전체 $m$개 이하를 얻는다. 필요한 여유의 지수는 2로 맞지만 로그 인자 하나가 남는다. [검산](all_bases/notes/rivers/verify_cutoff_delay.py)은 큰 자리올림 전후의 걸음 수 후보와 작은 블록의 배치를 대조한다.

[두 계수의 정량적인 평균](all_bases/notes/comparison/QuantitativeImages.md)에서는 큰 올림에서 시계 지연을 줄이는 데 필요한 자릿수를 $O(b)$로 제한하고, 여러 종료 시각을 함께 셀 때 마감까지 남은 칸의 수만 사용한다. [진법별 합류류 수 상계](all_bases/notes/rivers/RadixCount.md)는 임계값 아래에서 진행하는 블록 수를 선택한다. 같은 출구에서 출발한 경로가 뒤의 넓은 합류 구간을 놓칠 수 있는 길이는 많아야 하나다. 따라서 모든 출구를 놓고 한꺼번에 길이를 정하면 예외의 수가 $O(1/b)$ 비율로 줄어든다.

$m$을 $b-1$의 홀수 부분이라 하면 충분히 큰 모든 $b$에서 전체 합류류 수가 $O(m(\log b/\log\log b)^{2/3})$ 이하라는 손증명 후보를 얻는다. 이 상계의 상수는 진법과 이동량에 무관하다. $m$은 위상의 수이므로, 이 결과로는 순환 하나에 강이 몇 개 있는지 결정할 수 없다. [검산](all_bases/notes/comparison/verify_radix_counts.py)은 시간과 위치의 이동, 블록별 계수, 순환의 합산에 쓰인 자릿수 항등식을 확인한다.

[위상 수에 대한 선형 상계](all_bases/notes/rivers/LinearClasses.md)에서 위 로그 인자도 제거했다. 실제 블록에 들어오는 조건과 내부 기록을 셀 때의 조건을 분리한다. 큰 초기값을 허용하는 경우 한 칸을 더 기다린 뒤 작은 높이의 기록으로 옮긴다. 빨리 끝나는 기록 사슬은 그 길이만큼만 서로 다른 종료 위치를 만들 수 있다. 따라서 충분히 큰 모든 진법, 모든 $e\ge0$에서 전체 합류류 수가 **$O(m)$** 이하다. 상계의 상수는 진법에 무관하지만 1이라는 결론은 없고, 한 라벨의 여러 위상이 반드시 합쳐진다는 뜻도 아니다. [검산](all_bases/notes/rivers/verify_linear_classes.py)은 첫 구간의 계수 변화와 짧은 사슬의 개수 부등식을 다룬다.

[마지막 계수의 선택](all_bases/notes/comparison/LowerTerminal.md)에서는 조기 통과가 있는 회전 궤도에서 $c_r+2$ 이상인 계수의 부호 있는 점화식을 다룬다. 마감에 조금 못 미친 경우를 포함해 위상별로 기록이 하나만 남는다. 또 조기 통과를 한 시각 늦추어 $c_{r-1}\le c_r+3$을 얻는다. 모든 궤도에 조기 통과가 있으면 마지막 계수를 $\min(C,2+\max c_r)$로 낮춰 합류류 수를 셀 수 있다.

[라벨별 상계](all_bases/notes/rivers/NearPhaseCount.md)는 라벨의 위상들이 원 위에 고르게 퍼지고 회전 궤도의 수가 $b^{o(1)}$일 때 합류류가 라벨 길이의 $(1+o(1))$배 이하임을 보인다. [진법에 대한 평균](all_bases/notes/rivers/TypicalRadices.md)을 취하면 자연밀도 1인 진법 집합에서 전체 합류류 수가 모든 이동량에 대해 $m(1+O((\log b)^{-1/2}))$ 이하다. 이는 실제 개수의 점근식이 아니다. 서로 다른 위상들이 같은 순환 안에서 합류하는 문제는 여전히 남아 있다. [검산](all_bases/notes/comparison/verify_lower_terminal.py)은 부호식, 시간 이동, 순환 길이의 소인수 및 이진 구간 분할을 다룬다.

[회전 궤도 사이의 증인 이동](all_bases/notes/comparison/WitnessTransport.md)은 $q$만큼 시간을 늦출 때 지불할 계수의 증가량을 $s_b(q)+2$로 제한한다. 이 때문에 라벨별 상계에서 회전 궤도의 수 $g$ 대신 $\gcd(b,\ell)$의 크기만 쓰면 된다. 전체 진법별 상계의 오차에도 $\gcd(b,\varphi(m))$만 남는다. [검산](all_bases/notes/comparison/verify_witness_transport.py)은 지연의 자릿수 선택과 마지막에 버린 구간의 오차를 확인한다.

최소 회전 집합 수 $g$가 $N$ 이하이면 간격 0인 집합 하나로 충분하다. 간격 1인 집합이 하나라도 있으면 다른 간격이 더 커도 합류류가 유한하다. 이들 간격의 실제 크기에 대한 일반 상계는 아직 너무 크다. [정수 검산](all_bases/notes/rivers/verify_record_runs.py)은 블록 사이의 걸음 수와 순환 순서를 확인한다.

첫 단계는 짧은 시간에 다시 출발하는 후보들이 특정 시각에 몰리는 높이를 제외한다. 두 번째 단계는 가능한 진입 위치의 목록을 먼저 계산해 높이를 고른 뒤에야 실제 강의 연속 구간들을 한 번에 배치한다. 상한은 시작 높이 하나의 유한 출력 수와 순환의 길이의 합이다. [유한 검산](all_bases/notes/common/verify_height_choices.py)은 부호 공식, 높이별 나머지, 연속 구간의 접합을 확인한다. 정확한 통과 조건이 임의 진법에서 항상 성립하는지와 남은 대표들을 하나로 합치는 문제는 열려 있다.

### 순환의 길이와 무관한 세 자리 통과 임계값

비교식 $x_{i+1}=x_i+s_b(x_i)+1-\delta-s_b(i)$에서 위상은 $(x_i-i-\delta)\bmod D$이다. 이 순환의 원소를 $D$로 나눈 분포를 $\mu_b$라 하면, [한 자리에서의 평균 진행량](all_bases/notes/comparison/UnitRotation.md)을 이용해 임계값 $\Theta(\mu_b)$를 정할 수 있다. 처음에는 $b$걸음씩, 다음에는 $b^2$걸음씩 묶는다. 간격이 $D$인 같은 나머지류에서는 $b^3$에 닿기 전까지 한 걸음으로 순서가 뒤집히지 않아 부등식 형태에도 적용할 수 있다.

[세 자리 통과 정리](all_bases/notes/comparison/CubeThreshold.md)는 충분히 큰 진법의 **모든 순환**에 동시에 적용된다. 임의의 고정된 $\epsilon>0$에 대해 $\delta/b$가 임계값보다 $\epsilon$ 이상 작으면 명시된 초기조건에서 $O_\epsilon(b^2)$걸음 안에 $b^3$에 도달한다. 반대로 $\epsilon$ 이상 크면 $200b$ 이하의 작은 입력에서는 계속 $b^3$ 미만에 머물거나 음수가 되어 끝난다. 큰 입력에 대한 상계도 있다. 두 자리와 세 자리의 임계값은 고정된 비영 유리수 순환마다 다르다. 임계값에 가까운 범위와 통과 쪽에서 임의 높이까지 가는 문제는 남아 있다. [정수 검산](all_bases/notes/comparison/verify_cube_threshold.py)은 점화식과 좌표 변환을 다룬다.

위상 분포가 균일해지는 경우의 [수치 상하한](all_bases/notes/comparison/UniformRotation.md)은 $0.031400<\Theta<0.031408$이다. 이 범위는 [정수·유리수 구간 계산](all_bases/notes/comparison/verify_rotation_bound.py)에 의존한다. 임계값의 정의와 일반 정리는 이 계산에 의존하지 않는다. 여기서 판정 대상은 보조 점화식의 높이이며, 원래 두 강의 합류 여부는 아직 판정하지 못한다.

### 모든 높이에 공통인 비교식의 임계값

[평균 진행량을 반복하는 논증](all_bases/notes/comparison/RotationIteration.md)은 분포 $\mu$마다 한 수 $\Lambda(\mu)$를 정한다. $j$단계에서 진행 속도가 0인 구간의 양 끝을 $p_j,q_j$라 하면 $[q_j-1,p_j]$는 서로 포개지며 길이가 줄어든다. [지수 가중치를 이용한 추정](all_bases/notes/comparison/GeometricThreshold.md)에 따르면 길이는 한 단계마다 절반 이하가 되고 균일 분포에서는 4분의 1 이하가 된다. 공통점이 $\Lambda$이다. 앞의 두 자리 임계값과 세 자리 임계값은 각각 $p_1,p_2$로, 둘 다 $\Lambda$의 상한이다. 따라서 균일 분포의 $0.031400$을 전 높이 임계값의 하한으로 쓸 수 없다.
[속도 하한에 오차폭을 한 번만 쓰기](all_bases/notes/comparison/LinearMargins.md)는 모든 두 배 변환 불변분포와 $0<r\le1$에 대해 $f_j(\Lambda-r)\ge r/(512\cdot2^j)$, $f_{j,-}(\Lambda+1+r)\le-r/(512\cdot2^j)$를 준다. 한 칸 안에서 이미 전진한 거리가 클수록 다음 주기에 더 많이 나아간다. 그 거리의 역수를 세면 $r$을 단계마다 다시 곱할 필요가 없다.
[단위 길이보다 긴 구간의 속도 차이](all_bases/notes/comparison/UnitDrop.md)와 [네 주기 안의 오차 상쇄](all_bases/notes/comparison/FourPeriods.md)를 결합하면 각 자릿수 단계에서 같은 수의 주기를 써도 된다. [정수 비교식의 거듭제곱 오차](all_bases/notes/comparison/PowerMargin.md)는 모든 비영 라벨을 하나의 논증으로 다룬다. 임의의 $0<\alpha<1/6$을 고정하고 $b$가 충분히 크면 정규화한 비용 오차를 $b^{-\alpha}$로 잡을 수 있다. 따라서 같은 순환의 각 위상 묶음에서 실제 최대 높이의 임계값은 $|c_i+b\Lambda|\le b^{1-\alpha}+2$를 만족한다. 모든 높이에 대한 손증명 후보이며, 처음 적용 가능한 진법을 정한 결과는 아니다.
[움직이는 기준 경로에서의 위상 평균](all_bases/notes/comparison/MovingArgument.md)은 첫 단계에서 기준 높이를 고정할 때 생기는 오차를 줄인다. 짧은 순환에서는 한 바퀴씩 평균을 내고, 긴 순환에서는 정수 높이에 머무는 부분과 곡선을 따라가는 부분의 진동을 따로 계산한다. [세제곱근에 가까운 비용 오차](all_bases/notes/comparison/ThirdMargin.md)에서는 이후 단계의 짧은 끝 구간도 비교에 포함해 위 지수 범위를 **임의의 고정된 $0<\gamma<1/3$**으로 넓혔다. 정규화한 오차는 $b^{-\gamma}$, 정수 비용의 오차는 $b^{1-\gamma}+2$ 이하이다. $1/3$ 자체나 특정 시작 진법은 이 추정으로 확정하지 않았다.
[여덟 번의 반복](all_bases/notes/comparison/EightRotations.md)에서는 한 칸을 내려갈 때 반드시 지나는 시간 경계의 수를 센다. [정수 증서](all_bases/notes/comparison/verify_eight_rotations.py)로 8단계의 폭 $2^{-26}$, 9단계의 폭 $2^{-36}$을 얻었다. [명시적 단계 배분](all_bases/notes/comparison/EffectiveScales.md)은 첫 여섯 단계에서 네 주기마다 오차를 상쇄하고, 그 위에서는 비교할 주기 수를 줄인다. 큰 진법에만 의존하던 오차항을 모두 수치 부등식으로 교체해 [무한한 높이와 실제 합류](all_bases/notes/rivers/EffectiveTail.md)에 연결했다.
[이동 방향을 이용한 속도 차이](all_bases/notes/comparison/DirectionalDrop.md)는 두 비교 경로의 높이 차이를 한 칸 늘리는 동안 서로 같은 칸을 지나는 시간을 적분한다. [두 속도의 간격에 대한 상대 오차](all_bases/notes/comparison/RelativeWidth.md)에서는 처음부터 좁은 임계 구간이 이후 단계에서도 그 비율만큼 좁아짐을 보인다. 따라서 6단계에서의 남은 폭은 두 속도 간격의 하한인 $\omega$의 $3/2048$ 이하이다.
[한 칸 전체의 속도 하한](all_bases/notes/comparison/VelocityBounds.md)은 칸의 앞부분과 뒷부분에서 가능한 속도의 차이를 계속 추적한다. [첫 자리 오차의 명시적 상계](all_bases/notes/comparison/FrequencyWeights.md)는 한 바퀴를 다 돌 때와 중간에 멈출 때의 비용을 따로 계산한다. 두 결과는 진법별 라벨 검사를 요구하지 않는다.
[마지막 단계의 주기 경로](all_bases/notes/comparison/PeriodBarrier.md)는 한 주기 뒤 같은 높이로 돌아오는 경로를 위아래로 옮겨 두 상계를 모두 복구한다. 큰 올림에서 다시 시작할 때는 음의 깊이에 머무는 시간만큼 기준 경로를 늦춘다. [첫 자리의 삼각 가중 평균](all_bases/notes/comparison/TriangularClock.md)은 자릿수가 바뀌어도 시계를 처음부터 다시 세지 않아 끝점 오차를 전체 구간에서 한 번만 지불한다.
[시계 경계마다 회복되는 양](all_bases/notes/comparison/IntegratedDrop.md)을 적분으로 나타내면 시작점과 끝점의 손실을 한 번만 센다. [하강 속도의 격자 하한](all_bases/notes/comparison/DescentGrid.md)을 넣어 필요한 관측 시간을 더 줄인다. [약수가 큰 주파수 처리](all_bases/notes/comparison/FoldedWeights.md)에서는 이 주파수의 주기가 짧아진다는 사실이 시간 평균에서 생기던 약수 손실을 상쇄한다.
[마지막 비용 구간](all_bases/notes/comparison/CentralCosts.md)은 최종 비교에서 실제로 쓰는 비용만 보아 속도 차이의 하한을 키운다. [변하는 기준 경로를 따라 평균내기](all_bases/notes/comparison/MovingFrequency.md)는 기울기가 작아지는 시각을 고정하고 그때 가능한 공간 주파수를 합산한다. 정해진 한쪽 비용 오차를 허용했을 때 시각 평균의 나머지 오차는 $9000/\sqrt b$ 이하이다.

[회전 속도 함수의 극한](all_bases/notes/comparison/RotationStep.md)은 부호 구간과 다른 정보를 준다. 모든 두 배 변환 불변분포 $\mu$에 대해 $f_j(s)$는 $s<-\Xi(\mu)$에서 1, $s>-\Xi(\mu)$에서 0으로 수렴한다. 속도 1의 경계 $-\Xi$와 위에서 다룬 부호 구간의 경계 $\Lambda$를 구별해야 한다. [유한 단계에서의 판정](all_bases/notes/comparison/UnitFront.md)은 $\Xi$의 연속성과 한 주기 안에서 엄격하게 한 단위를 전진하는 비교 경로의 존재를 보인다.

[속도 $b$의 임계값](all_bases/notes/comparison/SpeedFront.md)은 이 경계를 정수 점화식으로 옮긴다. 정규화한 계수 $a/b$가 $\Xi$보다 고정된 양만큼 높으면 충분히 큰 초기 높이에서 한 자리 배수인 목표에 마감보다 늦어도 한 걸음 뒤에 도달한다. 그만큼 낮으면 고정된 배수의 시간으로는 목표의 고정된 비율도 전진하지 못한다. [유리수·정수 검산](all_bases/notes/comparison/verify_rotation_step.py)은 가중 좌표의 경계 통과, 한 주기의 부등식과 큰 자리올림 뒤의 복구식을 다룬다.

[속도 $b$의 유한 판정](all_bases/notes/comparison/FastBracket.md)에서는 한 최소 회전 궤도마다 정수 $f_r$를 계산한다. 계수가 $f_r$보다 작으면 시간 $b^h$ 안에 작은 시작점에서 오른 높이는 $o(b^{h+1})$이다. 계수가 $f_r+2$ 이상이고 $2b$ 이하이면 [두 단위 추적](all_bases/notes/comparison/FastTracking.md)으로 부호 비교가 마감에 목표를 넘거나 진법에만 의존하는 거리 이내까지 온다. 첫 계수의 후보는 세 정수이고 두 방향의 판정이 갈리는 곳은 $f_r,f_r+1$ 두 값이다. 단위 속도의 $d_r$와 구별한다. [검산](all_bases/notes/comparison/verify_fast_bracket.py)은 작은 차수의 도달집합과 자리올림·회복 부등식을 확인한다. $b^{O(b)}$ 크기의 점근적 판정 절차를 실용적인 계산으로 실행한 것은 아니다.

[첫 속도 $b$의 기록표](all_bases/notes/comparison/FastRecords.md)는 각 마감 위상에 기록을 최대 네 개 허용한다. 실패 기록이 있는 위상에서는 모든 큰 시작점이 성공한다. 반대로 실제 통과 기록이 하나라도 있으면 [계수를 한 단위만 올려도](all_bases/notes/comparison/FastOneUnit.md) 부호 비교에서 마감까지의 오차가 유계다. [검산](all_bases/notes/comparison/verify_fast_records.py)은 두 자리 길이가 다른 좌표 변환과 한 단위 추적을 다룬다.

[짧은 재출발 직전의 한 구간](all_bases/notes/rivers/FastPulse.md)에서는 $P=b^h$를 넘지 않고 시간 $Q=P/b$에 $P-MQ$ 이상까지 와야 하는 비교를 센다. $\beta=\Xi+\Lambda$가 양의 상수 이상이면, 임의의 초기 높이 중 폭 $Q$ 이내만 가능하다. 한 회전 궤도의 위상 수가 $u$일 때 각 계수에서 가능한 서로 다른 정수 끝값 수의 높이별 상평균은 $O(u/b)$이다. [검산](all_bases/notes/rivers/verify_fast_pulse.py)은 마지막 기록과 시계의 이동 관계를 확인한다.

[두 속도 사이의 통과 시간 상계](all_bases/notes/comparison/Interpolation.md)는 $\beta=\Xi+\Lambda$가 0에서 떨어져 있을 때 계수 $a/b$가 $-\Lambda$와 $\Xi$ 사이인 경우를 다룬다. 목표 $P=b^h$까지의 시간은 $Q=P/b$를 단위로 하면 지수 $(\Xi-a/b)/\beta$에 임의의 고정 양수를 더한 거듭제곱 이내다. 한 주기의 잔여 시간에는 속도 1로 다음 구간의 일부를 지나고, 시계의 자리올림 직후 속도 $b$로 나머지를 지나면 매 주기 한 칸을 더 확보한다. [정수 검사](all_bases/notes/comparison/verify_interpolation.py)는 두 종류의 대기식과 정수 시간 배분을 다룬다. 속도 $b$의 기존 노트에서 목표의 앞자리 계수가 $b$일 때 마지막 자릿수 차이에 $b-1$이 더해지는 항도 바로잡았다.

[통과 시간의 지수와 예외 궤도의 위치](all_bases/notes/comparison/PassageExponent.md)는 $\int\|x\|\,d\mu_b$가 0에서 떨어져 있을 때 반대 부등식까지 보인다. 시작 비율 $\theta$가 1과 떨어져 있고 $a/b+\theta$가 두 임계값 $-\Lambda,\Xi$ 사이에서 양 끝과 떨어져 있으면 첫 도달 시각 $T$는 $\log_b(T/Q)=(\Xi-a/b-\theta)/(\Xi+\Lambda)+o(1)$을 만족한다. 예외 블록의 경우 $q=j+C-c_r$라 두면 시작 깊이는 $w/P=(\Xi+\Lambda)(1-\log_b q)+o(1)$이다. 이전 위치 추정에 있던 최대공약수 조건은 없어졌다. 다만 $\log_b q$가 1로 가면 중심도 0으로 가므로 위치 추정만으로 개수 상계를 결론 내릴 수는 없다.

[시계의 첫 자릿수를 남긴 하계](all_bases/notes/comparison/HarmonicBound.md)와 [조화수 통과 시간](all_bases/notes/comparison/HarmonicPassage.md)은 앞선 지수로 구별되지 않는 $b/\log b$ 크기의 변화를 다룬다. $K=(\Xi+\Lambda)b/\log b$, $x=(a-a_0+b\theta)/K$라 하자. 위의 분포 조건과 $a\ge C$ 아래, $x$가 유계이고 1에서 떨어져 있을 때 $x<1$이면 $T/P\to1$이고, $x>1$이면 $H_k\le x\le H_{k+1}$에서 $T/(KQ)=(1+H_k-x)/k+o(1)$이다. $x=1$로 접근하는 경우의 양쪽 추정은 남아 있다. [유리수 검산](all_bases/notes/comparison/verify_harmonic_passage.py)은 구간 경계와 정수 시계 반올림을 확인한다.

[한 주기에서 얻는 여유](all_bases/notes/comparison/LagGain.md)는 분포가 0에 집중될 때 적용된다. 위치가 처음 0에 도달한 시각을 $c$, 그때까지 이동한 거리를 $w$라 하자. 처음 위치를 조금 내린 다음 $c$에서 속도 $w/c$의 짧은 구간을 끼운다. 이렇게 해도 한 주기에 한 단위를 넘을 수 없다면 다음 단계의 속도 부족분이 얼마나 커지는지 계산할 수 있다. 이 양자택일로 $O((\log\log b)^3)$단계 안에 경계를 $\beta=\Xi+\Lambda$에 비례하는 오차로 판정한다.

[회전 단계 수의 명시적 상계](all_bases/notes/comparison/RotationRate.md)는 임의의 두 배 사상 불변 확률분포에 대해 $0<\delta\le 10^{-3}$일 때 $N=\lceil10^{62}\delta^{-3}\rceil$단계로 $-\Xi$의 양쪽을 오차 $5\delta$ 이내에 잡는다. 한 주기의 앞섬도 $e^{-N}$ 이상으로 확보한다. 가중 좌표에서 속도가 1과 다를 때의 손실을 재고, 속도가 1에 가까울 때는 부족분의 역수를 더 큰 매개변수의 값으로 제어한다. [상수 검산](all_bases/notes/comparison/verify_rotation_rate.py)을 붙인 손증명 후보이며, $N$은 보조 함수의 반복 횟수다. 일반 정리가 성립하는 진법의 하한은 여전히 별개의 문제다.

[속도 $b$의 상대 오차 추정](all_bases/notes/comparison/RelativeSpeedB.md)으로 이 결과를 정수 비교에 옮기면 [조화수 통과 법칙](all_bases/notes/comparison/UniformHarmonic.md)과 동시 허용량의 상수 $2/3$에서 분포 조건을 없앨 수 있다. **모든 비영 순환**에 적용되고 $b/(\log b)^3\ll K\le2b/(3\log b)$이다. 여전히 $x\to1$에서는 두 시간 척도 사이에 차이가 있다. [유한 검산](all_bases/notes/comparison/verify_lag_gain.py)은 시간 삽입, 부족분의 증가, 자릿수 분리와 회복 시간의 부등식을 다룬다.

[유한 차수에서의 조화수 법칙](all_bases/notes/comparison/FiniteHarmonic.md)은 각 공간 경계에서 큰 초과량이 처음 생기는 시계 구간을 기록한다. 한 차수에서 하계가 실패하면 한 단계 더 작은 차수에서 더 엄격한 실패가 필요하며, 그 차이를 나타내는 정수쌍은 $b^2$개 이하다. 이로써 충분히 큰 진법에서 $h\ge b^{b^6}$ 전체에 통과시간 추정을 쓸 수 있다. 이 크기의 계산을 수행한다는 뜻은 아니다. [검산](all_bases/notes/comparison/verify_finite_harmonic.py)은 시계 접두부와 정수 부등식을 대조한다.

[긴 순환의 짧은 통과 시간](all_bases/notes/comparison/LongHarmonic.md)은 $\ell\ge b^{3/4}$일 때 조화수 법칙을 $x\to\infty$까지 연장한다. $L=\log b$, $s=(\log L/L)^{1/3}$, $K=\beta b/L$로 놓고 $2\le x\le sL$에서 비교 궤도가 $b^h$를 처음 통과하는 시간을 $T$라 하자. $x$도 커지면 $T/(Kb^{h-1})=\exp(\gamma_E-x+o(1))$이며 $\gamma_E$는 오일러 상수다. 따라서 통과 시간이 주어지면 시작 위치를 작은 칸 $b^{h-1}$ 단위로 $o(K)$ 오차까지 복원한다. [유한 항등식 검산](all_bases/notes/comparison/verify_long_harmonic.py)은 보간과 접두부 제거를 다룬다.

[정수 시계의 양 끝에서 세는 방법](all_bases/notes/comparison/IntegerPeriods.md)은 공간 한 칸을 마칠 때 필요한 작은 시계 수와 큰 시계 하나에서 마칠 수 있는 칸 수를 함께 센다. 시작 쪽에서 조화수 $H_i$, 끝 쪽에서 $H_{j+1}-1$이 나오고 두 지표의 곱이 전체 규모를 결정한다. [검산](all_bases/notes/comparison/verify_integer_periods.py)은 두 방향의 정수 합이 일치하는지 확인한다.

[긴 순환의 통과 시간 보정](all_bases/notes/comparison/SharpPassage.md)에서는 $\ell\ge b^{3/4}$일 때 $K'(\log K'+2\gamma-1)=\beta b$로 규모를 정한다. $\gamma$는 오일러 상수다. 조화수 구간 안에서 통과 시간의 오차를 $K'\exp(-(\log\log b)^{3/2})$의 상수배로 줄였다. 첫 구간의 중심이 $2K$에서 $2K'$로 바뀌므로 기존 식의 오차만 줄여 쓸 수는 없다. [검산](all_bases/notes/comparison/verify_sharp_passage.py)은 끝 시계 하나에 맞추는 계산, 접두부 변화, 정수 수열을 검사한다. 이 정밀도와 큰 진법 조건은 손증명 후보에 해당한다.

[속도 $b$의 임의의 고정 배수](all_bases/notes/comparison/WeightedBoost.md)는 순환과 무관한 하계 비교를 다룬다. 고정된 $M>1$에 대해 충분히 큰 $b$에서 계수가 $C_M b^2/\log b$ 이상이면 $b^h$까지 $b^{h-1}/M$ 안에 도달한다. 한 주기 안에서 이동한 거리를 여러 자리의 자릿수 합으로 가중해 세고, 주기를 세분할 때의 오차를 계수의 변화로 상쇄한다. [검산](all_bases/notes/comparison/verify_weighted_boost.py)은 부호가 있는 좌표 변환, 가중치와 그 미분의 항등식, 어긋난 자리의 개수 계산을 확인한다.

[두 가지 시간 눈금으로 얻는 상계](all_bases/notes/comparison/UpperBoost.md)와 [통과 시간의 양쪽 추정](all_bases/notes/comparison/HigherSpeed.md)으로 배수까지 정해진다. 시계 0에서 $x/P=u$로 출발하고 $u$가 1에서 떨어져 있을 때, $a\log b/b^2\to c>0$이면 높이 $P$의 첫 통과 시각은 $(1-u)e^{-c}P/b+o(P/b)$다. $a/b^2\to\alpha\in(0,1)$이면 $P/b$에 대한 시간 비율은 $b^{-\alpha+o(1)}$이다. 두 결과 모두 각 진법에서 차수를 먼저 충분히 크게 잡는다. [검산](all_bases/notes/comparison/verify_higher_speed.py)은 공간과 시간의 분할 깊이를 바꿀 때의 가중치와 계수 변화를 확인한다.

[속도 $b$ 근처의 오차](all_bases/notes/comparison/TightSpeed.md)를 더 줄였다. $a=O(b)$일 때 위상을 지정하지 않아도 길이 $t$인 부분 구간의 증가량은 $(1+O_k(\log b/b))bt+3P/b^k+o_h(P)$ 이하다. $k$는 임의의 고정 양의 정수다. $a/b\to\infty$, $\limsup a/b^2<1$이면 $\log((1-u)P/(bT))\sim a\log b/b^2$라서, 기존 통과 시간의 비가 1로 수렴하는 영역에서도 처음 줄어드는 양을 얻는다. [검산](all_bases/notes/comparison/verify_tight_speed.py)은 순증가량이 작을 때 앞으로 가는 걸음 수와 접두부 계산을 확인한다.

[지연을 줄이는 작은 자리올림](all_bases/notes/comparison/ShorterShifts.md)은 기존의 $U\mapsto U/b$ 대신 한 자리 배수인 $U=k b^p$를 사용한다. 매번 2배에서 32배 사이로 지연을 줄이면 고정 배수의 속도로도 충분하다. 한 단계에 필요한 자리올림 차수는 $O(b/\log b)$가 된다.

[지연 복구의 경계](all_bases/notes/comparison/LagThreshold.md)는 계수 $A$에서 $\alpha=A/b-\Xi$가 0과 1 사이의 양 끝에서 떨어져 있을 때, 마감 기록이 차수에 무관하게 유계인 초기 허용폭의 비율이 $\alpha^b e^{o(b)}$임을 보인다. 두 자리로 시계 이동량을 정해 복구하고 반대쪽에서는 지연이 매 구간 끝에 같은 크기로 남음을 보인다. [같은 크기에서의 합류](all_bases/notes/comparison/OneGapSynchronization.md)는 지연을 풀고 만나는 시각이 다섯 번째 절단점 이내임을 준다. 반면 서로 다른 크기에서는 같은 위상에도 $b/\log b$ 차수의 서로 다른 마감값을 만들 수 있다. 이 하계는 임의의 초기 입력에 관한 것으로 실제 강에서 그만큼 살아남는다는 결론은 없다. [경계 검산](all_bases/notes/comparison/verify_lag_threshold.py)과 [합류 검산](all_bases/notes/comparison/verify_one_gap_sync.py)은 이동식과 음수 쪽 복구를 확인한다.

[지연이 풀린 뒤의 재귀식](all_bases/notes/comparison/OneGapRecursion.md)은 다음 절단점까지 높게 남은 경로를 처음 성공하는 거듭제곱으로 분류한다. 밀도 1의 차수에서 성공 직후 임의의 고정 횟수만큼 결손 크기가 $1/b$씩 줄어든다. 이웃한 규모의 합류 여부는 위상당 한 번의 비교로 판정된다. 다만 모든 위상이 이웃 규모와 곧장 합쳐진다면 다음 차수에서는 같은 판정이 모두 실패한다. [검산](all_bases/notes/comparison/verify_one_gap_recursion.py)은 차수 변경과 이웃한 두 시계의 연결을 확인한다.

[특수 차수의 반사 항등식](all_bases/notes/comparison/OneGapSparse.md)은 $h=b^L+L+1$일 때 음수 입력 $x$와 양의 입력 $Db^L+x$의 다음 값이 일치하는 범위를 준다. 이 차수들에서 연속한 두 검사 위상의 기록이 모두 미달이면 둘째 검사까지는 반드시 성공한다. 여기서 밀도 1은 $L$에 관한 것이며, 전체 차수 $h$에 대한 밀도 1과 구별한다. [검산](all_bases/notes/comparison/verify_one_gap_sparse.py)은 반사와 움직이는 접두부, 공통 역상을 확인한다.

[거듭제곱을 하나 더해 내리는 방법](all_bases/notes/comparison/PowerLift.md)은 $c+1$에서 시작한 $x$에 $Q=b^n$을 더한다. $(b-1)Q$를 처음 지날 때까지 $Q+x$는 계수 $c$의 궤도다. **한 번** 예외 시작값을 빼면 충분히 큰 모든 $Q$에서 동시에 이 궤도가 성공한다. 따라서 고정 시계에서 거의 모든 $c+1$ 시작값은 무한히 살아남고, 거듭제곱 시점의 위치와 시계 비의 하극한은 $1-1/b$ 이상이다. 모든 시점에 대한 하극한도 $(b-1)/(2b-1)$ 이상이다. 고정 진법에서 속도 1이라는 결론은 아직 없다.

[마지막 미달 전의 기록](all_bases/notes/comparison/TerminalLaunches.md)에 쓰면 더 직접적인 제약이 생긴다. $c+1$에서 $dQ$ 시점의 끝값이 $(d-2)Q$ 이하면 그 앞의 높은 기록 중 어떤 것도 미달량 $Q/b$ 근방에 있을 수 없다. 또 차수 $n\asymp N$을 길이가 $\log N$보다 빠르게 자라는 구간에서 고를 때, 비율이 0으로 가는 차수만 제하면 **조기 도달과 모든 $Mn$ 이하 미달**이 동시에 배제된다. 여기서 $M$은 임의로 고정한다. 이 결론은 첫 번째 예외 경로 전체에 적용되며 초선형 미달들과 별도의 빠른 경로는 여전히 남는다. [검산](all_bases/notes/comparison/verify_power_lift.py)은 자리올림, 접두부, 시계 전환과 미달 해제식을 확인한다.

[임계 계수의 연속 성공 구간](all_bases/notes/comparison/MiddleLaunches.md)에서는 [지수 구간](all_bases/notes/rivers/ExponentBands.md)의 각 $r$에 대해 $P=b^r$, $Q=P/b$로 둔다. 첫 단위 속도 계수 $c$에서 $2Q+B_0$부터 임의의 고정 배수 $A_*KQ$까지는 같은 위상의 **모든** 시작값이 시계 $P$에서 만나 단위 속도로 이어진다. 긴 순환에서는 위쪽 끝을 $(\beta-\epsilon)(1-\log_b(c-a_0+2))P$까지 높일 수 있다. 마지막 $Q$번은 부호를 계산하는 차수 $r$을 유지한 채 시계 길이만 줄인다. 따라서 $[2Q+B_0,P)$에서 실패하려면 $P$에 아주 일찍 도달하고 $P-Q$ 시점에도 큰 초과량이 남아야 한다. [검산](all_bases/notes/comparison/verify_middle_launches.py)은 접두부와 두 종류의 시계 및 위상 변환을 확인한다.

[두 번의 연속 검사](all_bases/notes/comparison/SuccessiveTests.md)는 지수 구간을 가정하지 않는다. $c+1$에서 크게 미달하는 경로의 높은 기록 중 **다음 점검도 높은 경우** 미달량은 모든 큰 차수에서 $(1+O(\log b/b))P/b$ 이하이고, 전형적인 차수에서는 $(1+O(\log b/b))P/b^2$ 이하다. 후자는 길이가 $\log n$보다 빠르게 자라는 차수 구간마다 성립하는 비율이 1로 간다. 더 작은 경계에서의 계속 기록을 $P-P/b$ 근방의 성공 경로로 실현하는 것이 핵심이다. 끝에서 크게 미달한다는 가정을 빼도 큰 미달의 다음 높은 기록은 태그마다 두 후보로 좁혀진다. 실제 경로에서는 $(q-1)Q$ 이후의 멈춤도 직전의 빠른 통과를 강제한다. 마지막 높은 기록과 이 시점 이전의 멈춤은 따로 남는다. [검산](all_bases/notes/comparison/verify_successive_tests.py)은 크기가 다른 두 시계의 좌표와 위상 일치를 확인한다.

[속도 임계값 위의 부호 점화식](all_bases/notes/comparison/SignedFront.md)은 $\Xi<a/b<1+\Xi$의 양 끝에서 고정된 여유가 있으면 마감 시각의 미달량이 유계임을 보인다. 아래쪽에서는 한 위상마다 하나의 미달값, 중간에서는 두 상태 계산, 위쪽에서는 한 위상마다 하나의 이른 기록을 얻는다. 구간 사이에 남긴 좁은 범위는 기록을 분류하지 않아도 지나갈 수 있다.

[정수 점화식으로의 전달](all_bases/notes/comparison/DigitScales.md)과 [전 높이 비교 정리](all_bases/notes/comparison/AllDepthThreshold.md)는 다음 순서로 양화한다. 먼저 $\epsilon>0$을 고정한다. 충분히 큰 모든 $b$와 그 안의 모든 두 배 순환에 대해, $|\delta|\le2b$에서 $\delta/b\le\Lambda(\mu_b)-\epsilon$이면 명시된 시작 조건 아래 모든 $d b^n$에 그 시각까지 도달한다. $1\le d<b$이고 $n$에는 상한이 없다. 반대쪽 $\delta/b\ge\Lambda(\mu_b)+\epsilon$에서는 작은 입력으로부터의 높이가 유계이고, 큰 입력에도 다항식 상계가 있다. 높은 올림에서 직전의 후퇴량을 먼저 제어하므로, 고정된 자릿수에서 얻은 극한을 무한히 반복한다고 가정하지 않는다.

이는 임의의 순환 길이에 대한 손증명 후보이다. [정수 검산](all_bases/notes/comparison/verify_digit_scales.py)은 좌표와 올림 항등식을 확인한다. 작은 진법의 구체적 수치나 임계값에 가까운 정수 비용은 이 정리로 결정되지 않는다. 더구나 같은 순환을 회전하여 얻은 위상들은 분포 $\mu_b$가 같다. 실제 두 강을 합치려면 아직 위상별 걸음 수의 차이를 알아야 한다.

[순환 평균의 오차](all_bases/notes/comparison/RotationMargins.md)와 [자리별 오차 누적](all_bases/notes/comparison/ScaleError.md)을 정량화하면, [줄어드는 비용 오차](all_bases/notes/comparison/ShrinkingMargin.md)에서는 $\epsilon_b=\exp(-\sqrt{\log b}/10)$을 위 $\epsilon$ 자리에 쓸 수 있다. 따라서 충분히 큰 모든 $b$에서 합류류 개수의 상계 지수는 $2b\epsilon_b+5$ 이하이고, 라벨 하나에 맞춘 행의 오른쪽 합류 구간은 행 폭의 $1-8\epsilon_b$ 비율 이상이다. 정수 경계의 반올림은 별도다. 이 값은 점근적인 감소율이며, 실제로 어느 진법부터 적용되는지는 계산하지 않았다. 정수 비용으로 환산한 오차 $b\epsilon_b$는 여전히 커진다.

[한 칸을 내려가는 시간](all_bases/notes/comparison/DescentTime.md)을 이용하면 임계값 구간의 폭은 $\exp(-(\tfrac12-o(1))j^2\log j)$ 이하로 더 빨리 줄어든다. [정수 상하한 계산](all_bases/notes/comparison/verify_rotation_contraction.py)은 32단계에서 $2^{-225}$, 48단계에서 $2^{-1458}$ 이하를 준다. 이 수치는 극한 연산의 구간 폭이다. 정수 점화식에는 별도의 오차가 있어 [더 적은 단계로 얻는 비용 추정](all_bases/notes/comparison/FasterMargin.md)을 쓰면 위 결과들의 $\epsilon_b$를 충분히 큰 진법에서 다음 값으로 바꿀 수 있다.

$$
 \eta_b=\exp\!\left(-\frac{(\log b)^{2/3}(\log\log b)^{1/3}}{30}\right).
$$

균일 분포에서는 [같은 유리수 구간 계산의 면적](all_bases/notes/comparison/UniformRotation.md#5-a-separate-bound-for-the-threshold-at-all-depths)으로 전 높이 임계값에도 $0.016300<\Lambda<0.031408$을 얻는다. [실제 행 반복 정리](all_bases/notes/rivers/RowRegions.md)는 $P=b^h$, $d=P-Dh-1+\delta$일 때 행을 $P$개씩 묶는다. 실제 위상의 부호를 바꾼 순환에서, $(\delta+q)/b$가 임계값보다 충분히 작으면 $q$번째 묶음에서 적어도 한 번은 행이 반복된다. 충분히 큰 쪽의 마지막 연속 구간 전체에서는 반복이 많아야 한 번이다. 어느 위상에서 정확히 몇 번 더 반복되는지는 정해지지 않는다. [정수 검산](all_bases/notes/rivers/verify_sparse_threshold.py)은 좌표와 작은 깊이의 복구를 확인한다.

임의 진법에서 남은 핵심은 고정된 강의 **모든** 허용 시작점을 통제하는 일이다. [출구 검사](all_bases/notes/rivers/RankDensity.md)에서는 이동량에 따라 바뀌는 이웃쌍을, [밀도 경로](all_bases/notes/rivers/ReturnWindows.md)에서는 영원히 만나지 않는 예외 쌍의 수를 더 강하게 제한해야 한다.
