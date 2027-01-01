# 11~127진법의 조기 도달과 합류 판정

[최종 파일](../Classification/Native/Through127.lean)의 `Classification.through127`이 2~127진법의 합류 판정을 증명한다. 모든 음이 아닌 정수 이동량 $e$에 대해 $x+e>0$, $y+e>0$인 두 시작값을 허용한다. $b-1=2^\alpha m$이고 $m$이 홀수인 경우에는 `Classification.meetThrough127`에서 합류와 $2^i(x+e)\equiv y+e\pmod m$인 $i$의 존재가 동치다. 두 정리 모두 별도 비교 가정이 없다.

[영문 증명 안내](../../notes/rivers/LeanThrough127.md)에는 부호 비교, 역상 계산과 올림 회복을 연결하는 방법이 정리되어 있다. `Classification.Native.Exit.exact_cycles`는 여전히 조건부 중간 정리다. `Classification.Native.Small.inputs`가 각 행에서 그 전제인 `ExitEval.Inputs`를 공급한다.

## 가장 먼저 읽을 파일

1. [ExitRequests](../Classification/General/ExitRequests.lean)의 `Request.Input`이 한 요청의 목표다. 행은 $(b,x)$, 그룹은 $g$, 목표 계수는 $A$로 지정한다. 20개 예외는 `centered`에 $(b,x,g,A)$ 순으로 적혀 있다.
2. [ExitApply](../Classification/General/ExitApply.lean)의 `Prefix`는 부호 있는 비교 경로를 마지막 셀 직전까지만 다룬다. [마지막 셀 해설](../../notes/rivers/ExitTerminal.md)과 `Prefix.early`가 나머지를 맡는다.
3. [ExitCriterion](../Classification/General/ExitCriterion.lean)의 `Inputs.starts`가 [기존 조기 도달 정리](../Classification/General/StartCriterion.lean)와 연결된다. 각 행의 공통 계수는 모든 그룹에서 같은 초기 시계 한도 $I\ge2$를 쓴다. 초기 높이 $M$과 차수 $N$은 그룹별로 선택해도 된다.

| 요청 | 전체 | 부호 비교 완료 | 역방향 비교 완료 |
|---|---:|---:|---:|
| 공통 계수 | 1,278 | 1,263 | 15 |
| 낮은 계수 | 405 | 400 | 5 |
| 합계 | 1,683 | 1,663 | 20 |

낮은 계수의 405건은 폭이 1이고 실제로 필요한 후속 그룹의 바닥 계수가 공통 계수와 다른 경우다. 한 단위 차이만 검사하는 `Physical.Post.lower`를 이 목록의 조건으로 쓰면 안 된다. [요청 생성식](../Classification/General/ExitRequests.lean)의 `extra`가 모든 차이를 포함한다.

## 부호 비교와 역상 계산

$P=b^h$, $Q=b^3$로 둔다. 실제 계수와 기준 계수의 차이를 $\eta=A-a$라 하자. 마지막 $Q$개 입력을 역순 시계로 읽으면 목표 높이 $P$가 점화식에서 사라진다. [검사기](../Classification/General/ExitEval.lean)는 올림을 반영한 등차수열 위의 최댓값으로 부족량을 갱신한다. [검사기의 증명](../Classification/General/ExitTerminal.lean)은 $h\ge6$에서 성립한다. [위상 선택](../Classification/General/ExitEntry.lean)은 $h\ge8$을 쓴다. 한 부호 비교표가 여러 계수 요청에 쓰일 수 있다.

시각 $s=P-Q$까지의 비교는 [WordPrefix](../Classification/General/WordPrefix.lean)의 `prefix_ok`가 맡는다. 작은 입력에서 허용된 이른 음수 출력이 나오거나, 그때까지 비음수 경로가 유지되고 $x(s)+\eta\ge s+Z_k$가 성립한다. $k$는 초기 위상에 $s$를 더해 주기로 나눈 나머지다. 시작값과 내부값의 위상 간격이 서로 다른 표가 32개이므로 두 목록은 따로 검사한다. [위상 배열](../Classification/General/ExitLayout.lean)의 개수는 각각 5,185개와 5,281개다.

- [세 셀의 계산](../Classification/General/WordEval.lean)은 실제 높이 대신 네 자리 블록 끝까지의 부족량을 쓴다. [반복문 최적화](../Classification/General/WordFast.lean)의 동치 증명과 [시계 이동](../Classification/General/WordTranslate.lean)으로 셋째 자리에서 같은 내부 셀을 재사용한다. [반복](../Classification/General/WordRepeat.lean)은 임의의 높은 차수를 다룬다.
- [역방향 그래프](../Classification/Native/RevBlockData.lean)와 [짧은 차수](../Classification/Native/RecoverData.lean)가 함께 높은 올림 복구를 보장한다. [하한을 처음 놓친 경계](../Classification/General/WordLoss.lean)에서 복구를 적용하면 [WordStay](../Classification/General/WordStay.lean)의 귀납으로 다음 구간에 다시 붙는다.
- [나머지 20건](../Classification/Native/CenterData.lean)은 빈 구간까지 보존하는 역상 계산을 사용한다. [최종 결합](../Classification/General/EarlyExit.lean)은 두 방식에서 초기 시계 한도를 $b^5+b+1$로 통일한다.

## 재현

작업 폴더는 `generalization/all_bases/lean`이다. 첫 명령으로 일반 보조정리의 공리를 확인하고 두 번째 명령으로 수치 입력과 최종 정리를 결합한다.

```powershell
./check-general.ps1 -Threads 2
./check-through127.ps1 -Jobs 2 -Refresh
```

기존 집계를 읽어 최종 정리만 검사할 때는 `-Refresh`를 생략한다. 단계별 명령은 `./check-words.ps1`, `./check-reverse.ps1`, `./check-recover.ps1`, `./check-centers.ps1`이다. 각 명령은 `-Status`로 진행 기록을 확인할 수 있다. 일부 묶음만 실행한 경우에는 전체 결합을 따로 확인한다.

후보 데이터 생성기와 C 탐색 코드는 제안한 값만 공급한다. 진법·대표값·위상과 요청의 대응, 검사기 건전성은 커널로 확인하며 대규모 수치 검사는 `native_decide`를 쓴다. 최종 두 정리의 공리는 `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`이다.
