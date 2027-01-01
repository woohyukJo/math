# 257진법 이상의 비영 순환

[2~256진법](../Classification/Native/Through256.lean)은 기존 표의 큰 정수 검사에 `Lean.ofReduceBool`을 쓰며 추가 비교 가정 없이 완결됐다. [영 라벨](../../../zero_cycle/notes/AlignedZero.md)은 모든 진법에서 커널로 처리했다. 남은 대상은 임의로 큰 진법의 비영 순환이다.

## 시작 위치

전체 정리의 연결 파일은 [FromLarge.lean](../Classification/Native/FromLarge.lean)이다. `Classification.exactOfLarge`는 한 진법의 국소 입력을, `Classification.meetOfRemaining`은 모든 진법의 남은 입력을 받는다. 두 번째 정리는 **조건부**다. [Radix.Remaining](../Classification/General/RadixRemaining.lean)을 증명하는 것이 남은 목표다. 이를 참으로 간주하는 공리를 추가하지 않았다.

`Remaining`을 열면 $b≥257$, $b-1=2^a m$, $m$ 홀수, $1<m$이 주어진다. 길이가 $m$ 이하인 각 `Orbit b`에서 $d,C,N,L,g,B$를 정해 `Evidence`를 구성한다. $L$은 가장 큰 낮은 대표원이고 $B$는 묶음별 오른쪽 폭이다. $m=1$은 주기가 최소 2라는 정리로 비영 순환을 배제한다.

| `Evidence`의 필드 | 공급할 내용 |
|---|---|
| `schedule`, `run` | [단일 가중치](../Classification/General/RadixTimingWindow.lean) 또는 [조화합 검사](../Classification/General/RadixCrossAllowance.lean)의 수치 조건과 실패열 길이. 모든 진법에 해당 수치를 공급해야 한다. |
| `top`, `speed`, `span`, `peaks`, `lines`, `early` | [최대 대표원](../Classification/General/RadixUpper.lean)은 존재한다. 가격 차이, 선형 높이 상계, 속도 하계와 공통 조기 도달은 순환별로 증명해야 한다. |
| `delay`, `safety`, `cells` | 모든 묶음에서 첫 속도 가격의 한 단계 지연을 공급한다. 실패한 묶음에서는 높은 입력의 비음성과 [셀의 최고점 및 끝값 상계](../Classification/General/RadixProject.lean)가 필요하다. |
| `transfer` | 두 표가 모두 단일 기록일 때 [아핀 입력족](../Classification/General/PreFastPath.lean)을 구성한다. 기존 `PreExtract`의 작은 진법용 수치 조건이 남아 있다. |
| `release` | [Observation.Select](../Classification/General/RadixRecover.lean)를 공급한다. 시간 구간의 양 끝이 제외된 뒤, 반복 직후의 부호 경로가 왼쪽 또는 오른쪽 허용 폭에 도달함을 선택된 높이에서 보이면 된다. |

다음 작업으로는 `delay`를 먼저 다루기 좋다. 작은 진법의 [PreDelay.bound](../Classification/General/PreDelay.lean)는 $b≤256$인 표에 의존한다. 일반 진법의 [FastDelay](../../notes/comparison/FastDelay.md) §§2–4에서 $b≥640$의 반복 상계와 그 아래의 유리수 비교를 나눈다. [가변 회전 높이](../Classification/General/PreTower.lean)와 [엄격한 격자 부등식](../Classification/General/RadixTimingCut.lean)은 이미 사용할 수 있다.

## 검사

`generalization/all_bases/lean`에서 다음을 실행한다.

```powershell
./check-general.ps1 -Threads 3
./check-large.ps1 -Jobs 2
```

두 번째 검사는 256 이하의 기존 유한 입력을 다시 사용한다. 새 체크아웃에서는 `./check-large.ps1 -Refresh -Jobs 2`로 그 입력부터 준비한다. `General`의 정리에는 네이티브 공리가 없어야 하며, 256 이하 및 이 결과를 포함한 전체 조건부 정리에는 `Lean.ofReduceBool`이 남는다. `#print axioms`는 가정을 상수로 바꾸지 않으므로 조건부 여부는 정리의 타입으로 확인한다.

## 순환과 배치

[일반화 안내](../../notes/rivers/LeanArbitraryRadix.md)의 `Radix.Orbit`은 최소 대표원과 최소 주기를 담는다. [안정 순환의 구성](../Classification/General/RadixLift.lean)은 $b-1=2^αm$일 때 $α$걸음 뒤의 실제 나머지를 이 순환에 연결한다. [위상 묶음](../Classification/General/RadixGroups.lean)에서는 고정된 8 대신 $2^h>ℓ$이면 충분하다. 256 이하의 [기존 회전 정리](../Classification/General/PreTagOrbit.lean)도 이 일반 최대공약수 정리를 쓰도록 연결했다.

[최상위 환원](../Classification/General/RadixPlacement.lean)의 `classify`는 각 순환에 `Works`를 요구한다. `direct`는 지정 등차수열 위의 모든 충분한 높이, `selected`는 선택된 높이에 대한 이른 진입을 합류로 바꾼다. 임의 주기의 물리적 진입 추정은 아직 가정이다.

## 실패열의 산술 조건

[Radix.Prices.impossible](../Classification/General/RadixRingClosed.lean)은 $b≥257$에서 비영 순환 한 바퀴가 모두 실패할 때 필요한 조건을 배제한다. 가장 큰 낮은 대표원 $L$에 대해 가격은 6 이상 $L+2$ 이하이고 한 걸음에 최대 1만 하락한다. 각 위치에서 가격 또는 가격에 1을 더한 계수로 [역방향 점화식](../Classification/General/RadixBack.lean)이 $⌊b/2⌋-2$걸음 성립한다고 가정한다. 이 정리에는 유한 표와 `native_decide`가 없다. 실제 진입 실패에서 이 조건을 얻는 연결은 별도다.

[Run.Chain.blocked](../Classification/General/RadixRunStop.lean)는 묶음 수, [삼각합 상계](../Classification/General/RadixRunLength.lean), [구간의 최솟값을 전파하는 검사](../Classification/General/RadixRunGreedy.lean) 중 하나로 실패열을 배제한다. $D=b-1≤2^R$이고 $D>60R^2$이면 $K=⌊R/2⌋-1$에 대해 $KR-K(K+1)/2+11R$개면 충분하다. 구간 검사의 건전성을 증명했으며 257 이상 모든 개별 순환에 검사를 실행해 성공했다는 뜻은 아니다.

## 물리적 진입으로의 연결

[RadixClock](../Classification/General/RadixClock.lean)에서 진입 시간 $t$, 앞선 반복 횟수 $v$, 시작 지수 $k$에 대해 검사 위치를 $i=k+t+v$로 정의했다. 반복 직전 군은 $i+1$이다. 두 블록 사이에서 다음 진입이 충분히 크고 다음 반복이 유일하면 다음 검사 위치는 $i+1+b^h$다. [Route.segment](../Classification/General/RadixRoute.lean)가 이 식으로 실패열을 만든다. 2번 블록은 반복의 유일성과 진입 실패만 전파하고, 3번부터 $N+2$번까지만 가격 검사를 요구한다. 이어서 [from_passages](../Classification/General/RadixPassage.lean)가 실제 합류로 환원한다. `Inputs`의 배치별 진입 가정은 여전히 필요하다.

[Top.fast](../Classification/General/RadixUpper.lean)는 $b≥128$의 임의 주기에 대해 $L+3$ 이상의 계수에서 빠른 진입을 보인다. [Often.inverse](../Classification/General/RadixLaunch.lean)는 한 위상에서 정확히 기한에 명중하는 부호 있는 궤도가 임의로 높은 차수에 존재하면 원하는 길이의 역방향 식을 준다. `PreHigh`와 `PreZero`는 작은 진법 표의 소속 가정 대신 각각 `Ceiling`과 `CycleData`를 쓰도록 일반화했다.

## 중간 환원

[ComparisonInputs.classify](../Classification/General/RadixPaired.lean)가 $b≥257$의 비영 순환마다 남은 입력을 받는다. [영문 안내](../../notes/rivers/LeanArbitraryRadix.md) 끝의 표에 대응하는 다섯 필드는 다음과 같다.

* `Gate`는 조기 진입, 선형 상계, 폭, 마지막 목록과 1번 블록의 두 시간 상계를 받는다.
* `Price.Facts`는 속도 하계, 실제 실패 군의 두 계수 중 하나에서의 영 선행, 이웃 군 비교를 받는다.
* `Run.Blocked`는 위의 산술 정리로 닫을 수 있다.
* `Delays`는 2번부터 $N+1$번의 사전 시간 상계다. 2번에서는 모든 군에 필요하다.
* `SelectedTests`는 3번부터 $N+2$번의 국소 비교다. [보통 경로](../Classification/General/RadixBefore.lean)의 초과량과 [부호 경로](../Classification/General/RadixDepart.lean)의 시작 깊이가 같다. 시계는 앞쪽의 마지막 출력이 $T+1$, 뒤쪽의 시작이 $T$다.

이 입력에서 실제 시작값 두 개의 진입을 다시 증명할 필요가 없다. 늦은 반복의 상계, 유일성, 직전 블록의 진입 실패, 첫 폭이 1인 마지막 블록의 논증과 이른 도달까지 [Gate.supply](../Classification/General/RadixGate.lean)가 담당한다. 위 입력을 모든 진법에 공급하는 일은 아직 남아 있다.

## 두 계수의 말단 표

[PreTag.Tower](../Classification/General/PreTower.lean)로 회전이 안정되는 높이를 매개변수화했다. 기존의 8은 작은 표에서만 사용한다. [첫 표](../Classification/General/RadixMarks.lean)의 `first_tables`와 [다음 표](../Classification/General/RadixTower.lean)의 `two_lists`는 임의의 주기에 대해 각각 영 선행 조건 또는 위상별 단일 기록을 준다. 첫 표에서는 한 단계 지연이 여전히 필요하며, 높은 입력의 비음성은 해당 계수의 조기 도달 또는 두 자리 추적 증인에서 [도출](../Classification/General/RadixProtect.lean)한다. 두 표가 동시에 단일 기록인 경우의 배제는 별도다.

## 가변 자릿수 추적

[가변 자릿수](../../notes/rivers/LeanVariableMesh.md)는 $n=\max(24,1+⌈\log_2 b⌉)$다. 기존 129개의 길이 $b$짜리 추적 상계 계산을 처음 10단계와 마지막 18단계의 공통 수열로 바꾸고, $n>24$는 지수 부등식으로 닫았다. [RadixHalf](../Classification/General/RadixHalf.lean)는 묶음 크기 $u$에 대해 $2u+2≤b$를 증명한다. [RadixProject](../Classification/General/RadixProject.lean)는 한 개의 안정 기록과 `CellBound`에서 모든 시작 위상에 필요한 짧은 단어를 만든다. `PreFloor.Supply`는 시작 높이 상계를 매개변수로 받으며, 현재 2차식이면 된다.

[RadixTransfer](../Classification/General/RadixTransfer.lean)는 두 표가 함께 주어졌을 때 아핀 입력족을 실제 빠른 진입으로 바꾼다. [RadixTwoLists](../Classification/General/RadixTwoLists.lean)에서 `LocalLine`의 가정이 남아 있다. 기존 표의 유한 검사는 이 논증과 별개다.

## 내부 시간 비교

[LocalInputs.classify](../Classification/General/RadixLocal.lean)는 중간 정리다. [RadixSlope](../Classification/General/RadixSlope.lean)는 같은 짧은 단어와 한 칸 시계 이동으로 이웃 실패 군의 가격 차이를 증명한다. [RadixInnerUniform](../Classification/General/RadixInnerUniform.lean)의 두 유리수 가중치는 257 이상에서 공통이다. [RadixInnerRates](../Classification/General/RadixInnerRates.lean)가 지역 상계를 모아 두 번째 계수의 상계와 높이 선택용 내부 탈출을 함께 준다. 이 세 조건을 따로 가정할 필요가 없다.

남은 핵심은 `Gate`와 `Price.Estimates.localLine`, 길이 선택, 시간 지연, `Heights`의 공급이다. `LocalLine.cell`은 짧은 단어를 얻는 전제이며 전체 진법에서 아직 닫히지 않았다.

## 하나의 가중치를 쓰는 시간 상계

[Timing.Inputs.classify](../Classification/General/RadixTimingReduction.lean)는 단일 가중치 경로다. [Timing.Window](../Classification/General/RadixTimingWindow.lean)의 가중치와 공통 하계가 있으면 마지막 목록, 1번 블록과 나머지 전부의 시간 부등식이 동시에 나온다. 증명은 시작 높이와 종료 시각 양쪽의 $h^3+1$ 오차를 허용한다. 일반적인 여러 구간 경로는 `LocalInputs.classify`도 그대로 쓸 수 있다.

## 두 자리 시계와 조화합

[Crossing.Inputs.classify](../Classification/General/RadixCrossInputs.lean)는 단일 가중치와 [정수 조화합](../../notes/rivers/LeanCrossing.md) 양쪽을 받는다. 각 높이의 실제 구간에서 계수가 하계 이상인 첫 셀을 택한다. 더 싼 셀은 선형 상계로 건너뛰며 차수가 충분히 높으면 건너뛰는 동안 목표에 닿지 못한다. `Crossing.Certificate.delay`는 각 문턱의 유리수 질량 비교와 마지막 정수 합계 비교로부터 두 축의 세제곱 오차를 허용하는 시간 상계를 준다. 모든 진법에 이 수치를 공급한 상태는 아니다.

## 고정 24단계 수열의 확대

[Crossing.common_scale](../Classification/General/RadixCrossScale.lean)과 [Crossing.schedule](../Classification/General/RadixCrossAllowance.lean)을 먼저 본다. $80s≤k$, $12k≤b$에서 고정 수열을 $s$배 하고 첫 항을 제외한 나머지에 단위 가격 초과분의 절반을 더할 수 있다. 검사량은 진법 크기와 무관하다. 영 초과분, $k=80s$, 시간 폭 $56s$, 초기 폭 2에서는 같은 가중치의 단일 검사가 실패하는데 조화합은 통과한다. 이 수치 비교와 실제 군의 속도 하계 검증을 구분한다.
