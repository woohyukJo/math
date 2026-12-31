# 11~127진법 조기 도달의 남은 조건

[최종 집계](../Classification/Native/ExitData.lean)의 `Classification.Native.Exit.exact_cycles`는 **조건부 정리**다. $11\le b\le127$, $b-1=2^\alpha m$, $m$이 홀수이고 그 진법의 모든 행에 [ExitEval.Inputs](../Classification/General/ExitCriterion.lean)가 주어지면, 임의의 음이 아닌 이동량 $e$에 대해 `ExactCycles b m e`가 성립한다. 두 시작값은 각각 $x+e>0$, $y+e>0$을 만족해야 한다.

## 가장 먼저 읽을 파일

1. [ExitRequests](../Classification/General/ExitRequests.lean)의 `Request.Input`이 한 요청의 목표다. 행은 $(b,x)$, 그룹은 $g$, 목표 계수는 $A$로 지정한다. 20개 예외는 `centered`에 $(b,x,g,A)$ 순으로 적혀 있다.
2. [ExitApply](../Classification/General/ExitApply.lean)의 `Prefix`는 부호 있는 비교 경로를 마지막 셀 직전까지만 다룬다. [마지막 셀 해설](../../notes/rivers/ExitTerminal.md)과 `Prefix.early`가 나머지를 맡는다.
3. [ExitCriterion](../Classification/General/ExitCriterion.lean)의 `Inputs.starts`가 [기존 조기 도달 정리](../Classification/General/StartCriterion.lean)와 연결된다. 각 행의 공통 계수는 모든 그룹에서 같은 초기 시계 한도 $I\ge2$를 쓴다. 초기 높이 $M$과 차수 $N$은 그룹별로 선택해도 된다.

| 요청 | 전체 | 마지막 셀 검증 완료, 앞부분 필요 | 별도 역방향 비교 필요 |
|---|---:|---:|---:|
| 공통 계수 | 1,278 | 1,263 | 15 |
| 낮은 계수 | 405 | 400 | 5 |
| 합계 | 1,683 | 1,663 | 20 |

낮은 계수의 405건은 폭이 1이고 실제로 필요한 후속 그룹의 바닥 계수가 공통 계수와 다른 경우다. 한 단위 차이만 검사하는 `Physical.Post.lower`를 이 목록의 조건으로 쓰면 안 된다. [요청 생성식](../Classification/General/ExitRequests.lean)의 `extra`가 모든 차이를 포함한다.

## 1,663건에서 확인한 범위

$P=b^h$, $Q=b^3$로 둔다. 실제 계수와 기준 계수의 차이를 $\eta=A-a$라 하자. 마지막 $Q$개 입력을 역순 시계로 읽으면 목표 높이 $P$가 점화식에서 사라진다. [검사기](../Classification/General/ExitEval.lean)는 올림을 반영한 등차수열 위의 최댓값으로 부족량을 갱신한다. [검사기의 증명](../Classification/General/ExitTerminal.lean)은 $h\ge6$에서 성립한다. [위상 선택](../Classification/General/ExitEntry.lean)은 $h\ge8$을 쓴다. 한 부호 비교표가 여러 계수 요청에 쓰일 수 있다.

나머지 목표는 허용된 작은 초기값에서 이른 음수 출력이 나오거나, 시각 $s=P-Q$까지 비음수 경로가 유지되면서 $x(s)+\eta\ge s+Z_k$가 성립함을 보이는 것이다. $k$는 초기 위상에 $s$를 더해 주기로 나눈 나머지다. 생성 파일의 `entry`와 `middle`에는 후보값이 들어 있다. 이 값에 이르는 앞부분의 부등식은 아직 증명하지 않았다.

다음 수학 단계는 [세 셀의 부호 비교](../../notes/rivers/GeneratedCycles.md)와 [높은 올림에서의 회복](../../notes/rivers/OrbitWindows.md)이다. `entry`는 그룹 수 $G$를 간격으로 읽고 `middle`은 $\gcd(\ell,Q)$를 간격으로 읽는다. [위상 배열 검사](../Classification/General/ExitLayout.lean)에서 기준값의 범위, 합동식, 두 간격과 모든 인덱스를 커널로 확인했다. 두 간격이 서로 다른 표가 32개라서 시작값은 5,185개, 내부값은 5,281개다. `middle_next`와 `terminal_index`를 다음 단계에서 재사용할 수 있다. 나머지 20건은 [CenteredCells](../../notes/rivers/CenteredCells.md)의 역방향 판정을 통해 같은 `ByClock` 결론을 얻는 경로다.

## 재현

작업 폴더는 `generalization/all_bases/lean`이다. 전체 프로젝트 빌드가 필요하지 않다.

```powershell
./check-general.ps1 -Threads 2
./check-exits.ps1 -Jobs 3 -Refresh
```

두 번째 명령은 순서대로 기존 높이·속도 자료, 블록 그래프, 네 자리 비교, 7차 초기 손실과 마지막 셀 검사를 준비한다. 입력과 산출물의 지문이 일치하는 묶음은 재사용한다. 앞 단계의 집계가 있으면 `./check-exits.ps1 -Jobs 3`만으로 마지막 셀과 최종 결합을 검사할 수 있다. `-Status`는 진행 내역만 보여 준다. `-Parts '0,1'`은 지정한 묶음만 확인하므로 전체 결합 검사는 별도로 실행한다.

원본 탐색 코드에서 생성 파일을 다시 만들어 대조하는 명령은 `python -B ../notes/rivers/emit_exit.py --check --jobs 5`다. 1,277개 비교표, 5,185개 마지막 위상의 입력 수 상한은 4,379,393,856이다. [생성기](../../notes/rivers/emit_exit.py)와 [C 탐색](../../notes/rivers/exit_words.c)은 후보를 제시한다. 수치 묶음은 Lean의 `native_decide`로 확인한다. [요청 대응표](../Classification/General/ExitPartition.lean)는 진법별로 분할해 순수 커널로 확인했다. 전체 표를 한 번에 검사하는 방식은 메모리가 23GB를 넘어 중지했다. 여덟 구간으로 나눈 커널 검사의 단독 실행은 약 64초, 최대 작업 메모리 약 2.1GiB였다. `Classification.Native.Exit.exact_cycles`는 `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`에 의존한다.
