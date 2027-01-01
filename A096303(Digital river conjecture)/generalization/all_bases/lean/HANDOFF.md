# 일반 디지털 강 Lean 정리와 검사

[결과 개요](../../README.md) · [연구 지도](../../RESEARCH_MAP.ko.md) · [영문 증명 색인](../../PROOF_INDEX.md)

## 빌드와 검사

`generalization/all_bases/lean/`에서 실행한다. 처음부터 전체를 빌드할 때 16개 병렬 작업으로 32GB 메모리가 소진된 적이 있다. 아래 예시는 현재 PowerShell 세션에서 Lean 스레드 수를 3으로 제한한다.

```powershell
$env:LEAN_NUM_THREADS = "3"
./check.ps1
```

Lean 4.19.0 코어를 쓰며 `lake build`, `lake env lean Check.lean`,
`lake env lean Audit.lean`의 결과로 공리 보고 1500건을 확인하고 `axioms.txt`를 갱신한다.
허용 공리는 `propext`, `Classical.choice`, `Quot.sound`이다. 공리를 쓰지 않은 정리도 포함하며, 정리 이름별로 한 번씩 검사한다.
`lakefile.toml`은 저장소 내부의 원 프로젝트 일곱 개를 상대경로로 참조한다.
이진법은 `../../../lean`, 나머지는 `../../base03/lean`, `../../base04/lean`,
`../../base05/lean`, `../../base09/lean`, `../../power_family/lean`, `../../zero_cycle/lean`이다.
소스의 사본이나 별도의 외부 패키지가 필요하지 않다. 각 프로젝트의 빌드 캐시는 Lake가 관리한다.

## 전 진법 공통 증명의 형식화

**[최신 인계와 재개 순서](handoff/README.md)** · [높이 상계](handoff/Peaks.ko.md) · [속도 하한](handoff/Speed.ko.md) · [지연 출발](handoff/Launch.ko.md)

11–256진법의 1,142행, 3,896그룹에서 높이 상계와 기울기 $b$의 계수 하한을 모두 확인했다. 높이 상계 전체와 계수 하한 중 1,083행은 `Classification.Native`에 분리했으며 `Lean.ofReduceBool`에 의존한다. `./check-general.ps1`이 검사하는 일반 증명들과 아래 기존 보고서에는 이 의존성이 없다.

[2~127진법의 전체 판정](Classification/Native/Through127.lean)은 `Classification.through127`과 `Classification.meetThrough127`이다. 11~127의 [조기 도달](handoff/Early.ko.md)을 모두 연결해 [정지 뒤 끝점](handoff/Post.ko.md)의 가정을 해소했다. 이 두 최종 정리는 큰 수치 검사의 `Lean.ofReduceBool`에 의존한다. `./check-through127.ps1 -Jobs 2 -Refresh`로 재현한다.

[2~256진법의 전체 판정](Classification/Native/Through256.lean)은 `Classification.through256`과 `Classification.meetThrough256`이다. [128~256의 증명](../notes/rivers/LeanThrough256.md)은 [공통 조기 도달](Classification/Native/CommonExit.lean), [정지 시각과 실패 라벨](handoff/Pre.ko.md), [기록 수 상계](../notes/rivers/LeanRecordCounts.md)와 [안쪽 부호 비교](Classification/General/PreExtractLaw.lean)를 결합했다. 8,989개 구간 조건은 커널로 계산하며, 기존 유한 입력을 포함한 최종 정리는 `Lean.ofReduceBool`에 의존한다. `./check-prehold.ps1 -Refresh -Jobs 2`로 두 구간을 함께 검사한다.

[일반화 검사](GeneralCheck.lean)는 기존 1,500건 검사와 분리했다. 이 디렉터리에서 `./check-general.ps1`을 실행하면 지정된 모듈만 빌드한 뒤 각 정리의 공리를 확인한다. 기본 Lean 스레드 수는 2이다.

- [자릿수 합 지정](Classification/General/Interpolation.lean)은 진법과 서로소가 아닌 배수도 다룬다. [높이 선택](Classification/General/HeightChoice.lean)은 임의의 등차수열에서 쓸 수 있는 높이를 준다.
- [행 합류](Classification/General/RowMerge.lean)와 [실제 반복](Classification/General/Increasing.lean)은 지정된 위상에 맞춰 이미 배치한 유한 목록의 합류를 보인다.
- [유한 목록 전체](Classification/General/BridgeCycle.lean)에 대해 모든 $b\ge3$에서 식 (1)의 정확한 반복 횟수와 실제 공통 도착점을 증명했다. [마지막 구간으로의 환원](Classification/General/EarlyRectangle.lean)은 두 궤도 모두 고정된 폭 안에 도달하면 된다는 정리다. `BoundedEntrance`는 미리 정한 등차수열에서 충분히 큰 모든 배치에 대해 도달을 요구한다. 일부 높이만 쓰는 논증에는 별도의 선택 정리가 필요하다.
- [여러 순환의 동시 배치](Classification/General/JointRectangle.lean)는 미리 정한 유한 목록에 대해 안쪽 구간의 크기와 위치를 독립적으로 정한다. [두 구간의 연결](Classification/General/FastPlacement.lean)에서 `pair_timed`는 `FastExit`를 가정하고 손증명의 식 (8)을 도출한다. 이 가정은 빠른 구간에 들어간 궤도가 정해진 범위의 위치로 나온다는 뜻이다.
- [연속 실패의 배제](Classification/General/Obstruction.lean)는 가능한 마지막 반복을 역순으로 좁혀 간다. [구체적인 1,142개 표](Classification/General/ObstructionData.lean)에서 필요한 유한 부분은 커널로 판정한다.
- [시간 부등식](Classification/General/MassData.lean)은 가중치 한 개를 쓰는 4,210건과 470개 구간으로 나눈 나머지 9건을 검증한다. 보조 상계 702건은 모두 단일 가중치 표를 재사용한다. [각 표에 필요한 검사와의 대응](Classification/General/RequestsData.lean)은 부호를 유지한 채 계수와 시간 범위를 대조한다. [정확한 개수](Classification/General/RequestsCounts.lean)도 커널에서 판정한다. `../notes/rivers`에서 `python -B emit_requests.py --all --check --jobs 7`을 실행하면 원 계산을 한 번 거쳐 세 종류의 입력 파일을 함께 비교한다.
- [직선의 기울기별 상계](Classification/General/LinePrice.lean)는 정수인 지수와 계수를 허용한다. [오차 여유](Classification/General/MassSlackData.lean)는 정규화한 가중치 단위로 두 번에 걸쳐 각각 $10^{-14}$을 허용한다. [극한에서 유한 부등식으로의 전달](Classification/General/LimitPrice.lean)의 `sampled_row`는 각 구간의 가중치 증가량을 허용되는 직선으로 오차가 사라지도록 제어해야 한다.
- [점화식의 선형 성장](Classification/General/LinearComparison.lean), [계수에 따른 손실](Classification/General/CoefficientGrowth.lean), [충분히 낮은 계수에서의 상한](Classification/General/NegativeFloor.lean)은 임의의 $b\ge3$에 대해 증명했다.
- [유한 격자에서 상한에 가까운 구간을 뽑는 정리](Classification/General/CoarseExtremal.lean)와 [두 점에서의 강직성](Classification/General/Rigidity.lean)을 증명했다. [기록의 증가를 실제 점화식으로 환원](Classification/General/RecordCaps.lean)하고 [가중치 비율의 공통 상한과 집중](Classification/General/Concentration.lean)을 적용했다. [추출 정리](Classification/General/Focused.lean)는 고정한 해상도마다 충분히 큰 표본에서 성립하는 상계만 필요로 한다.
- [가중치 증가율과 직선의 연결](Classification/General/BernoulliLines.lean)에서 `bernoulli_lines`는 정확한 첫 도달 경로의 수열과 가중치 증가율 문턱으로부터 실제 직선의 실현을 보인다. [직선 추출](Classification/General/SelectedBand.lean)과 [시간 표에의 연결](Classification/General/SelectedTiming.lean)을 함께 확인한다.
- [높은 기울기 배제](Classification/General/HighLine.lean)의 `Realizes.high_twice`는 모든 $b\ge11,v\ge2$에서 $b^v<2c$를 보인다. [유리수 가중치](Classification/General/FastPrice.lean)를 사용한 전 구간 부등식으로, 진법별 검사는 없다.

- [최초 진입](Classification/General/BoundaryEntry.lean), [부호 있는 시계](Classification/General/ChartTrace.lean), [음수 깊이 상계](Classification/General/ReverseChart.lean)는 한 블록 안에서 실제 궤도와 점화식을 잇는다. 같은 칸에 연속으로 두 번 위치해도 시계가 전진할 수 있으므로 `BlockMark`를 써서 반복을 판정한다.
- [그룹 계산](Classification/General/HoldGroups.lean)은 먼저 만난 블록의 마지막 반복과 다음 블록의 유일한 반복을 연결한다. [높이 선택](Classification/General/SelectedEntrance.lean)은 국소 통과와 예외 집합에 대한 가정에서 두 궤도에 함께 쓸 높이를 고른다. `RowSuccess.of_progression`은 미리 정한 등차수열을 쓰고, `RowSuccess.of_shifts`는 예외를 제외한 뒤 높이를 고른다.
- [마감 시각 도달의 배제](Classification/General/InverseHit.lean)는 초기값이 목표보다 $b+1$ 이상 작을 때 마감 시각의 첫 도달이 계수 1과 초과량 0을 강제한다고 보인다. [투영](Classification/General/Projection.lean)과 [위치의 포착](Classification/General/PositiveLead.lean)은 마지막 칸의 두 추정과 실제 반복 조건을 받는다.
- [마지막 칸의 추정](Classification/General/MatchedCells.lean)은 묶음마다 낮은 계수 하나에서의 선형 상계와 이른 도달 배제로 충분하다. [초기 시간 검사](Classification/General/EarlyTiming.lean)의 `capture`는 실제 첫 도달의 최대 기록에 대해 필요한 기울기 상계를 받고, 커널이 검증한 0번 블록의 표를 적용한다.
- [뒤따르는 시간 검사](Classification/General/SiteTiming.lean)는 첫 도달의 최대 기록에 대한 상계를 받아 진입 높이와 마감 시각에 각각 $h^3+1$의 여유를 준다. [실제 반복에의 적용](Classification/General/SiteMarks.lean)은 이른 마지막 반복이 있을 때 그 반복의 유일성과 오른쪽 진입의 배제를 보인다.
- [묶음의 상계](Classification/General/GroupTiming.lean)를 가정할 때 강화한 속도는 실제 후보가 남은 경우에만 쓴다. [늦은 마지막 반복](Classification/General/LastMark.lean)의 경우 낮은 계수 하나의 선형 상계에서 [두 구간 논증](Classification/General/DelayedWord.lean)을 통해 끝의 높이를 제어한다.
- [유한 상계 검사](Classification/General/PeakRotations.lean)와 [두 자리 구간 생략](Classification/General/PeakSkipRotations.lean)은 무한한 시작 위치에 대한 선형 상계를 도출한다. [11진법의 적용](Classification/General/PeakElevenRow.lean)은 커널 계산으로 끝난다. [순서에 따른 속도 검사](Classification/General/OrderedCheck.lean)에서 [31진법 한 행](Classification/General/OrderedExample.lean)의 하한 5를 확인했다.
- [네 행 장벽](Classification/General/BarrierSpeed.lean)의 `Barrier.speed`는 $b\ge11$과 $h\ge6$에서 두 기존 계수 중 작은 쪽으로 목표 $qb^h$에 시각 $qb^{h-1}+1$까지 도달함을 증명했다.
- [11–256의 조건부 판정](Classification/General/FiniteReduction.lean)은 표마다 `RowSuccess`를 요구한다. [왼쪽 진입](Classification/General/LeftLaunch.lean)과 [마지막 정지의 존재](Classification/General/DelayReach.lean)는 각각 폭 상한, 공통 조기 도달과 폭 하한을 가정한다. [마지막 블록](Classification/General/FinalBlock.lean)은 실제로 허용되는 진입에서 `FreshMark`를 얻는다. [증명과 남은 입력](handoff/Launch.ko.md)을 참조한다.

`Obstruction.Passage`의 두 조건은 11~256의 실제 궤도에서 도출했다. [257 이상](handoff/Large.ko.md)은 가변 주기와 위상 묶음에 대한 진입 판정을 [조건부 최종 정리](Classification/Native/FromLarge.lean)까지 연결했다. [남은 입력](Classification/General/RadixRemaining.lean)의 `Radix.Remaining`을 실제로 증명하는 작업은 남아 있다. `./check-large.ps1 -Jobs 2`로 기존 유한 입력과 이 연결을 함께 검사한다.

## 2진법부터 10진법까지의 전체 판정

[Statement.lean](Classification/Statement.lean)은 자릿수 합, 반복, 합류를 정의한다. 독립적인 자릿수 재귀식과 반복으로 재진술한 [Audit.lean](Audit.lean)과 [공리 보고서](axioms.txt)를 함께 참조한다.

| 범위 | 주요 정리 | 구현 |
|---|---|---|
| 전 진법에서 모든 강이 합류하는 조건 | `Classification.classification`, `ordinary`, `allDrifts` | [Classification](Classification.lean) |
| 0번 강의 합류류 | `oddClass`, `zeroBasin`, `zeroClass` | [Basin](Classification/Basin.lean) |
| 2~10진법 전체 | `throughTen`, `Audit.throughTen` | [ThroughTen](Classification/ThroughTen.lean) |
| 4진법 | `base4`, `Audit.quaternary` | [Odd](Classification/Odd.lean) |
| 6진법 | `senaryCycles`, `senaryIff`, `senaryCount` | [Six.Complete](Classification/Six/Complete.lean) |
| 7진법 | `septenaryCycles`, `septenaryIff`, `septenaryCount` | [Seven.Complete](Classification/Seven/Complete.lean) |
| 8진법 | `octalIff`, `octalCount` | [OctalComplete](Classification/OctalComplete.lean) |
| 10진법 | `decimalIff`, `decimalCount`, `decimalRepresentative` | [Decimal.Complete](Classification/Decimal/Complete.lean) |

## 증명 경로

- `Classification/Statement.lean`은 Init만 가져온다. 자연수 나눗셈을 이용한 자릿수 합,
  직전 항으로부터의 반복, 허용 조건과 합류를 독립적으로 정의한다.
  `Audit.lean`은 자릿수 합을 한 자리 덧붙이기로 명세하고 첫 스텝부터 진행하는 별도 반복으로
  같은 정리를 표현한다. `Audit.existsDigits`와 `Audit.unique`가 명세의 존재성과 유일성을 보인다.
- `Classification/Core.lean`에서 m=b−1, X=m(d+1)−d를 택한다.
  Tⁿ(x)+d ≡ 2ⁿ(x+d) (mod m)이므로 X와 X+1이 합류하면 m은 2의 어떤 거듭제곱을 나눈다.
  `divisor`는 이를 지수에 대한 귀납으로 처리한다.
- `Classification/Odd.lean`은 3진법과 5진법의 기존 국소 증명에 임의의 d를 적용한다.
  국소 이동량이 c>d이면 1을 c−d개 이어 붙인 접두 숫자를 쓰고, 첫 진입 오차에 d를 포함한다.
  9진법과 17 이상인 계열은 원 프로젝트의 임의 이동량 정리를 쓴다. 4진법은 별도의 정확한 판정을 가져온다.
- `Classification/Rows.lean`은 이진법의 `rows_dom`, `phys_rows`와 부호 귀납을 결합한다.
  마지막 A행의 공통 출력과, 그 직전까지 모든 입력이 같은 접두 블록 안에 있다는 사실을 동시에 얻는다.
- `Classification/Binary.lean`에서 이진법의 처음 두 구간 정리 `two_intervals`와 위 결과를 잇는다.
  충분히 큰 q를 골라 상위 d비트를 모두 1로 고정한다. 이 접두 숫자를 떼면 각 입력에서
  F의 갱신은 정확히 T_d의 갱신이다. 마지막 공통 출력이 블록 경계에 이르거나 넘어도
  `peel`은 이전 입력들에만 경계 조건을 요구하므로 결론이 유지된다.
- `Classification.lean`은 a = 0, 1, 2, 3과 a ≥ 4를 합쳐 충분조건을 완성한다.

## 0으로 들어가는 나머지의 합류류

`Classification/Basin.lean`의 `oddClass`는 b−1 = 2ᵃm, m 홀수일 때 허용된 시작점 중
m이 x+d를 나누는 모든 x가 정확히 하나의 합류류를 이룸을 증명한다. 이 집합에 속한 x와
임의의 허용된 y가 합류하는 필요충분조건은 m이 y+d를 나누는 것이다.
`zeroBasin`과 `zeroClass`는 같은 조건을 두 배 갱신을 반복하여 법 b−1에서 0에 도달하는
성질로 나타낸다. `zeroRepresentative`는 이 합류류에 양의 대표가 존재함을 보인다.
`aligned`는 처음부터 법 b−1에서 0인 경우이다.
특히 `decimal`은 10진법에서 양의 정수 x가 9의 강과 합류할 필요충분조건이 9 ∣ x임을 보인다.
6 이상인 진법은 `zero_cycle`의 두 결과를 가져오고 2, 3, 4, 5는 기존 판정을 사용한다.

## 여러 순환의 합류 판정

`Classification/Cycles.lean`의 `Meet.cycle`은 합류하면 두 이동값이 법 m에서 같은 두 배 순환에 속함을 보인다.
`SameCycle.align`은 순환이 같을 때 법 m에서 나머지가 일치하는 시각으로부터 양쪽에 a걸음씩 더 진행하여 법 b−1에서 나머지를 맞춘다.
따라서 `equalResidue_iff`에 의해 전체 판정은 법 b−1에서 **같은 0 이외의 나머지**를 가진 모든 쌍을 합치는 문제와 동치다.
출발 시각에 나머지가 같더라도 멀리 있는 블록에 진입할 때 서로 다른 위상에 놓일 수 있다.

`Labels.lean`은 6·7·8·10진법의 나머지 순환표를 검사한다.
`Reduction.lean`의 `octalLower`, `decimalLower`는 각 이동량에서 서로 만나지 않는 양의 시작점 세 개가 존재함을 증명한다.
`decimalNecessary`는 10진법에서 합류하면 두 이동값과 9의 최대공약수가 같음을 보인다.

### 네 블록을 이용하는 충분조건

아래는 모듈별 증명 과정이다. 각 단계의 남은 조건은 그 중간 정리에 필요한 가정을 뜻한다. 6·7·8·10진법의 최종 판정은 위 표의 정리에서 모두 증명되었다.


`Gate.lean`은 경계 직전의 한 블록을 이용한 오차 추정과 나머지의 이동을 처리한다.
`Carry.lean`은 필요한 자릿수 합을 1을 이어 붙인 접두부로 실현한다.
`Chain.lean`의 `Gate.fromChains`는 서로 다른 걸음 수를 허용하여 각 블록의 첫 통과를 실제 궤도로 옮긴다.
[영문 증명](../notes/common/LeanBlocks.md)에 정확한 입력 범위와 증명 경로가 있다.

`sevenFromBlocks`가 요구하는 법 3의 비영 순환에 대한 `Blocks`는 `Seven.blocks Seven.Rows.transfers`로 증명했다.

`Blocks`는 무한히 큰 척도에서의 국소 경로를 요구한다. 손증명의 유한 부등식과 실제 비교 경로가 모두 필요하다.
`decimalOfExact`는 전체 판정을 가정할 때 최대공약수 조건을 얻는 마지막 단계다.

### 행 반복과 첫 통과

[부호가 있는 행 비교](../notes/common/LeanClock.md)는 기존 0번 강의 보조정리를 이용한다. 범위는 6≤b≤16이다.

- `Clock.runTime`, `Clock.phase`는 행 i에서 r회 반복했을 때 실제 걸음 수 i+r와 위상을 증명한다.
- `Clock.passage`는 충분히 큰 h에서 P = bʰ, H = (b−1)h, 계수 0≤a≤2(b−1)일 때의 첫 통과를 보장한다. 입력 오차가 P+H 이내이면 P−1에서 2P걸음 사이에 다음 블록에 도달하며 출력 오차도 P+H 이내이다. `Clock.recover`는 마지막 행의 부호에 따라 이 오차를 정확히 복원한다.
- `Reverse.sharp`는 임의의 고정 계수 상한 및 자연수 q에 대해 충분히 큰 X에서 역방향 오차가 X/b^q 이하임을 증명한다. `Reverse.signed`에서 이를 음수 구간에 적용하고, `Clock.recoverTwo`에서 두 시계 자릿수 합이 작을 때 두 걸음 이내의 부호 회복을 보인다.
- `Clock.blocks`는 `Stages`를 `FourBlocks`로 옮긴다. 아래는 8진법 환원 과정을 시간순으로 기록한 것이다. 각 단계에서 남았던 가정은 마지막 절까지 모두 증명했다.

### 8진법의 마지막 합류

[영문 검증 범위](../../base08/notes/LeanOctal.md)에 여섯 경로의 매개변수와 결론을 정리했다.
`Terminal.fromMark`는 통과 위치에서 남은 행과 다음 블록의 경로를 연결한다.
`OctalCheck`에서 여섯 번의 유한 검사를 커널이 계산한다. `OctalScale`과 `OctalMerge`는 계산한 좌표의 자릿수 합과 실제 경로를 증명한다.
`Octal.scales`는 l≥5이고 l≥e인 모든 l에서 필요한 배치를 만든다.

`Octal.fromMarks`는 8진법의 남은 가정을 `ToMarks second 1`과 `ToMarks first 3`으로 줄였다.
세 블록을 지나 마지막 블록에 들어온 모든 허용 궤도가 세 지정 위치 중 하나를 방문한다는 두 명제이다.
지정 위치에 도달한 이후의 합류는 두 순환 모두에서 Lean으로 증명했다.

### 8진법의 마지막 8192행

[영문 증명](../../base08/notes/LeanWindow.md)에서 P = 8ʰ, H = 7h, I = P−8192로 둔다.
`Octal.Window.fromDeficit`은 마지막 블록에서 IP+8192부터 IP+8297까지의 구간에 도달하면
해당 라벨의 세 지정 위치 중 하나를 방문함을 증명한다. `OctalWord`의 두 커널 검사는 106가지 오차에 각각 위상 조건을 적용한다.
`Octal.prepare`는 두 진입 구간에서 시각 0, 1 또는 2의 비교로 옮기며 시각 2에서는 높이가 10 이상이다.

`Octal.fromBounds`의 가정은 순환별로 다음 두 추정이다. 두 추정이 같은 M을 써야 한다.

- `Earlier`에서 앞의 세 블록을 지난 오차 u가 8u≤9H 또는 P≤u+M을 만족한다.
- `OrdinaryBound`에서 높이 M 이하의 허용 비교가 음수가 되거나 P에 도달하지 않고 I에서 [I−106,I−1]에 들어간다.

M은 2H 이상 P 미만이며 척도에 따라 고를 수 있다. 이 가정들이 성립하면 `Octal.fromMarks`로 이어진다.

### 8진법의 64행 도달 하한

[영문 증명](../../base08/notes/LeanAscent.md)은 기존 4096행 국소 탈출 검사를 64행으로 바꾼다.
`Ascend.direct`는 나머지별 단조성을 써서 초기 높이 19 미만의 커널 검사를 더 큰 입력으로 확장한다.
`Ascend.aligned`는 경계 아래로 한 번 떨어질 때의 복구도 포함한다.
`Ascend.smallFall`은 올림 자릿수가 2, 3인 경우의 최대 복귀 지연을 각각 3, 5로 제한한다.
`Ascend.chooseBoundary`가 다음 경계를 정하고, `Ascend.lower`는 올림 자릿수 4 이상의 복귀 가정 `LargeFall`에서 모든 양의 64의 배수에 대한 도달 하한을 유도한다.
상한은 별도 증명이 필요하다.

### 모든 올림에 대한 복귀와 마지막 블록의 환원

[영문 증명](../../base08/notes/LeanWait.md)과 `OctalLower.lean`의 `Ascend.largeFall`이 위의 복귀 조건을 증명했다.
올림이 4∼73자리이면 512행 역방향 검사를 이용한다. 74자리부터는 `Ascend.zeroBound`가 자릿수 p를 ⌊p/8⌋로 줄여 귀납한다.
`Ascend.alignedLower`에는 더 이상 복귀 가정이 없다. 계수 a와 a+1 모두에서 적합한 시작점은 모든 양의 64의 배수 E를 시각 E 이내에 도달하거나 넘는다.

`Octal.fromUpper`는 중간 단계의 조건부 분류 정리다. `Earlier`는 그대로 남는다. `OrdinaryBound`는 `UpperBound`로 줄었다.
I = P−8192라 할 때 허용된 양의 비교 경로의 시각 j≤I에서 높이 y에 대해 아래를 보이면 된다.

- y<P이다.
- y≥I이면 j+4096≥I이다.
- j=I이면 y<I이다.

`Ascend.retention`과 `Octal.ordinaryOfUpper`가 이 상한과 도달 하한을 결합해 시각 I에서 [I−106,I−1]을 얻는다.

### 8진법 상한을 지연 부등식으로 환원

[영문 증명](../../base08/notes/LeanUpper.md)의 두 후보 공식과 길이 4096의 상한 계산을 Lean 커널로 검증했다. `Envelope.weak`는 계수가 a−1 이하일 때의 진입 한도 140을 처리하고 `Envelope.longFloor`가 임의의 큰 거듭제곱 한도로 확장한다.
`Envelope.upper`는 아래 지연 가정을 받아 앞서 요구한 세 상한을 모두 보인다.

중간 충분조건은 `Octal.fromLaws`에 명시되어 있다. 이 단계는 두 순환 각각에 다음 두 조건을 요구한다.

- `Envelope.DelayLaw a`는 k≥10일 때 임의의 허용 시작 시각에서 높이 8^(k−7) 이하로 출발하면 시각 4097·8^(k−5)까지 8^k에 도달하지 않는다는 조건이다. 위상은 정확히 두 배가 되고 증가는 상한 부등식을 만족해야 한다.
- `EntryLaw`는 앞선 세 블록 통과 후의 조건이다. 앞서 `Earlier`에 쓰였던 M을 8^(h−8)로 고정한다.

두 조건의 결합 및 전체 궤도로의 복귀를 증명했다. 이 단계에서 지연 부등식과 진입 조건을 가정했다.

### 8진법 지연 부등식의 증명

[정수 비용 증명](../../base08/notes/LeanDelay.md)과 `Octal.Cost.delay`가 두 계수의 `DelayLaw`를 모두 증명했다. 512개 높이의 정수표 두 개를 커널로 검사하고, 자릿수를 한 자리씩 늘릴 때 구간 경계를 넘는 점프까지 포함해 비용 부등식을 보존함을 보였다.
[별도 검산](../../base08/notes/verify_octal_cost_seed.py)은 유리수 연산으로 표를 재생성해 Lean의 상수와 비교한다.

중간 정리 `Octal.fromEntries`에서 남은 가정은 `EntryLaw second 1`과 `EntryLaw first 3`이다.
두 물리 라벨 각각에서 앞선 세 블록을 지난 마지막 블록의 입력 u가 8u≤9H 또는 P≤u+8^(h−8)을 만족해야 한다.

### 8진법의 늦은 반복과 끝에서 두 번째 블록

[영문 증명](../../base08/notes/LeanGate.md)과 `Octal.GateBound.lateRepeat`는 끝에서 d번째 앞 블록(d=1,2,3)에서
시각 d·P/8+8^(h−8) 이후의 반복이 다음 오차 v를 8v≤9H 또는 P≤v+8^⌊h/2⌋ 안으로 보냄을 증명한다.
`hasRepeat`는 계수 a+1 블록에서 반드시 반복이 일어남을 보인다.

`Octal.GateBound.fromGate`는 남은 `EntryLaw`를 각 순환의 네 조건으로 나눴다. 아래 조건은 이 정리의 **가정**이다.

- `FirstTwo`는 처음 두 블록의 통과 오차를 제한한다.
- `Burst`는 큰 비교 입력에서 시각 P/64+1까지 P에 도달하는 조건이다.
- `Relaunch`는 이른 반복 뒤 작은 입력이 다시 P에 도달하는 조건이다.
- `GateDelay`는 계수 a+1에서 작은 양의 비교 입력이 너무 일찍 P에 도달하지 않는다는 조건이다. 계수 a에 대해 이미 증명한 `Cost.delay`와 구분한다.

### 8진법의 조기 통과

[속도 하한 증명](../../base08/notes/LeanSpeed.md)에서 `Octal.Speed.speedEight`는 계수 8 이상인 비교가 초기 시각 0∼9에서 T = 8^k, k≥3에 대해 시각 T까지 8T에 도달함을 보인다.
`Octal.Speed.burst`는 h≥64에서 `Burst`를 증명한다. 시계와 위치의 경계가 서로 다를 때도 적용되는 복귀 정리와 90걸음 이내의 커널 계산을 이용한다.

`Octal.GateBound.fromThree`에는 각 순환의 `FirstTwo`, `GateDelay`, `Relaunch`가 남아 있다.

### 8진법의 이른 반복 후 재도달

[재도달 증명](../../base08/notes/LeanRestart.md)에서 `Octal.Restart.every`는 부호 있는 높이 w를 P+w로 바꿔 임의의 초기 시각 i≤P/64를 처리한다.
P=4096인 기초 사례에서는 시각 545까지만 커널 검사를 하고 64행 정리에 연결한다.
`Octal.Restart.relaunch`가 h≥64에서 두 순환의 `Relaunch`를 증명한다.
[독립 검산](../../base08/notes/verify_octal_restart.py)은 유한 시작점의 집합을 직접 전파한다.

`Octal.GateBound.fromTwo`에는 각 순환의 `FirstTwo`와 `GateDelay`만 남아 있다. `GateDelay`의 계수는 a+1이다.

### 8진법 끝에서 두 번째 블록의 지연

[구간별 통과 비용](../../base08/notes/LeanCell.md)을 이용해 `Octal.Cell.delay`가 h≥16인 두 순환의 `GateDelay`를 증명했다.
정수로 환산한 64걸음 비용 검사, 경계 양쪽에 대한 절반씩의 부과, 한 번에 건너뛴 구간의 추가 비용 상계, 자릿수 귀납으로 얻은 99% 하한을 결합한다.
[독립 검산](../../base08/notes/verify_octal_gate_cell.py)은 여섯 개 정수표를 재생성한다.

앞선 조건부 분류 정리는 `Octal.GateBound.fromFirstTwo`이다. 두 순환 각각에서 충분히 큰 배치의 처음 두 블록을 통과한 오차 u가
u≤P/8+49h 또는 P≤u+8^⌊h/2⌋임을 증명해야 한다. 이 조건을 받으면 이후의 두 블록과 최종 합류는 모두 증명됐다.

### 8진법의 두 번째 블록에서 반복을 배제할 구간

[공통 구간 환원](../../base08/notes/LeanQuiet.md)에서 `Octal.GateBound.fromQuiet`는 두 순환의 `NoMiddleRepeats`를 가정한다.
Q = P/8일 때 첫 블록을 통과한 모든 허용 입력에 대해 두 번째 블록의 행 i가 Q+2 ≤ i < 2Q+8^(h−8)인 동안 반복이 없다는 조건이다.
Q와 Q+1의 반복은 허용하고 이후의 늦은 반복은 이미 처리했다.
`quietTransfer`가 이 조건에서 `FirstTwo`의 오차 범위를 증명한다. 아래에서 (1,2,4)에 대해 이 구간의 반복을 배제한다. (3,6,5)는 두 가지 충분조건으로 환원했다.

### 8진법의 유한 격자와 구간 비용

[유한 시간 하한](../../base08/notes/LeanGrid.md)을 22단계와 12단계의 정수 부등식으로 검증했다. `Octal.Grid.passage`는 임의의 두 시각 사이에 통과한 구간만 과금한다.
`Grid.onePower`와 `Grid.seven`은 계수 a+1의 상계를 준다. `Grid.largeEntry`는 h≥72, 초기 높이 7·8^(h−2)+8^(h−17) 이하에서 8^(h−1)+8^(h−5)시각까지 8^h에 도달하지 않음을 증명한다. [독립 검산](../../base08/notes/verify_octal_grid.py)이 두 경로를 재생성한다.

### 8진법의 반복 시각과 계수 4

[반복 시각 정리](../../base08/notes/LeanFourth.md)에서 h≥74이고 R=P/64, Q=P/8일 때 두 순환 모두 두 번째 블록의 [R,Q+1]에서 반복이 있으면 이후의 금지 구간에서 반복이 없다.
`Octal.Fast.speed`는 계수 4에서 두 순환에 대해 각각 4걸음, 2걸음의 지연을 허용한 속도 하한을 준다.
`Octal.GateBound.fourthQuiet`는 물리 라벨 (1,2,4)에 대해 첫 블록의 출력 범위 `FourthInput`과 초기 지연 `FourthDelay`를 가정한다.

### 두 순환의 남은 조건

[두 순환의 조건 정리](../../base08/notes/LeanSides.md)와 `Octal.GateBound.fromSides`를 참조한다.
`Octal.Early.jump`는 h≥64에서 계수 3의 허용 비교가 8^(h−2)−14h 이상에서 시작하면 시각 2Q까지 P에 도달함을 증명한다. 초기 시각 0∼3에서 시각 3Q까지 도달하는 귀납을 거친다.

- 물리 라벨 (1,2,4)에서는 `SideOne`이 첫 블록의 `FourthInput`과 `FourthDelay`를 요구한다.
- 물리 라벨 (3,6,5)에서는 `SideThree`가 첫 블록 시각 Q의 `SplitAtQ`와 계수 3의 `ThirdDelay`를 요구한다.

이 네 가지는 `fromSides`의 충분조건이다. 아래 단계에서 하나를 증명하고 다른 하나를 더 구체적인 조건으로 바꾼다.

### 계수 4의 지연과 계수 5의 작은 입력

[증명과 수치](../../base08/notes/LeanQuartic.md)는 위 네 조건 중 `FourthDelay`를 h≥74에서 증명한다. `Classification/Quartic/`에 관련 모듈을 모았다. 13/14 가중치로 첫 진입 비용과 위상을 보존한다. 초기 빌드에서 Start와 Full의 커널 계산에 시간이 걸린다.

`Octal.GateBound.fromRemaining`의 가정은 `FifthLaw`와 `SideThree`이다. (1,2,4)의 첫 블록에서 시각 2Q의 모든 값이 4L+8^(h−17) 이하이거나 [2Q,P)에 반복이 있으면 h≥80에서 다음 블록의 입력 조건이 성립한다. 아래 단계에서 큰 입력을 처리해 이 양자택일을 중간 구간의 배제로 환원한다.

### 계수 5의 큰 입력과 남은 열린 구간

[큰 입력의 귀납](../../base08/notes/LeanHigh.md)은 작은 규모의 도달 뒤 계수 2 구간을 한 번 더 사용한다. `Octal.High.all`의 기초 사례는 m=3에서 세 위상을 최대 963걸음 전개한다. `Octal.GateBound.highAtTwo`는 h≥80에서 2Q의 높이가 6L−35(h−2) 이상이면 [2Q,5Q)에 반복이 있음을 보인다.

`Octal.GateBound.fromGap`은 (1,2,4)의 `GapLaw`와 (3,6,5)의 `SideThree`를 가정한다. 전자는 2Q에서 4L+8^(h−17)보다 크고 6L−35(h−2)보다 작은 값이 없다는 조건이다. 이후 단계에서는 [반복 시각](../../base08/notes/EightTiming.md)과 [지연](../../base08/notes/EightLag.md)을 이용해 이 구간을 배제한다.

### 중간 구간에서 지연 정리로의 환원

[반복 시각과 남은 지연 정리](../../base08/notes/LeanTiming.md)를 참조한다. h≥80과 충분히 큰 h에서의 두 걸음 회복을 가정하면, 중간 구간에 있는 상태는 시각 Q+2R에서 8^(h−8)개 행 안에 반복을 강제한다. 시각 Q의 상태는 4Q보다 크고 6Q−35h보다 작아야 한다. `Grid.lagPeak`는 m≥70에서 계수 3의 7R 구간을 18단계로 처리한다.

`Octal.Timing.fromLag`는 `LagLaw`와 `SideThree`를 가정한다. 전자는 m=h−2에 대해 계수 4의 경로가 시각 C+2까지 높이 8C에 도달하지 못하면 시각 8^m의 값이 7·8^m 이하라는 명제다. C는 0 이상 8^m 이하인 64의 배수이며, 초기 높이는 7m+19 이하이다.

### (1,2,4) 합류 완료

[지연 정리와 전체 연결](../../base08/notes/LeanLag.md)을 참조한다. `Classification.octalOneIff`는 임의의 고정 이동량 e와 허용된 시작점 x, y에 대해, x+e의 법 7 나머지가 1, 2, 4 중 하나라면 y+e의 나머지도 이 셋 중 하나일 때에만 두 강이 합류함을 양방향으로 증명한다. 별도 지연 가정이 없다.

관련 모듈은 `Classification/Lag/`에 있다. 512시각의 역방향 표, 3·4차의 짧은 상계, 5·6차의 64걸음 전이, 7∼69차 공통의 17단계 경로를 커널로 검사한다. 70차부터는 기존 18단계 경로를 쓰고, 초기 높이 제한이 커지면 두 차수를 내려가는 귀납을 적용한다.

이 단계에서 다음 대상은 (3,6,5)였다. `Octal.fromThird`의 유일한 가정 `SideThree`는 충분히 큰 배치에서 시각 Q의 `SplitAtQ`와 계수 3의 `ThirdDelay`를 요구한다.

### (3,6,5)의 범위 분리 완료

[마지막 구간을 이용한 증명](../../base08/notes/LeanSplit.md)과 `Octal.Third.split`이 시각 Q의 두 범위를 증명한다. 7R에서 Q까지 마지막 구간만 사용하며, 64의 배수에서 이른 도달을 배제하는 계수 1의 귀납을 쓴다. 기초 사례는 512시각의 역추적과 3584걸음 상계다.

`Octal.Third.classification`의 유일한 가정은 `Octal.Third.DelayLaw`다. 충분히 큰 h에서 (3,6,5)에 속하는 계수 3의 비음수 경로가 5L+8^(h−17) 이하에서 출발하면 시각 2Q+8^(h−8)까지 P에 도달하지 못함을 보이면 된다.

### 8진법 합류 판정 완료

[계수 3 지연 정리와 전체 증명](../../base08/notes/LeanCubic.md)을 참조한다. `Octal.cubicWindow`는 h≥88에서 높이 5L+8^(h−17) 이하인 계수 3 경로가 시각 8193·8^(h−5)까지 3986·8^(h−4)+8^(h−21) 이하임을 보인다. 이 정리로 `Octal.Third.DelayLaw`를 증명해 마지막 가정을 제거한다.

- `Classification.octal e`는 `ExactCycles 8 7 e`를 증명한다.
- `octalIff`는 법 7의 세 라벨로 판정한다. `octalThree`는 (3,6,5)의 합류를 따로 제공한다.
- `octalCount e`는 세 양의 대표가 서로 만나지 않으며 모든 허용된 출발점이 이들 중 하나와 만난다는 명제다.
- `Audit.octal`은 한 자리 덧붙이기로 정의한 임의의 자릿수 합에 대해, 다른 방식으로 반복을 정의하여 y+e의 나머지가 x+e의 1배, 2배, 4배 중 하나와 같은지로 판정한다.

`Classification/Cubic/`에 512걸음 구간의 비용 증명과 유한 격자 증명을 모았다. 32개 높이 구간과 512개 진입 위치를 검사한다. 한 번에 처리하는 계산량을 제한하기 위해 각 검사 파일에서는 작은 묶음의 정리를 순서대로 검사한다. 메모리가 부족하면 전체 빌드 전에 다음 명령으로 무거운 부분을 먼저 순차 빌드할 수 있다.

```powershell
foreach ($name in @('Start0','Start1','Start2','Start3','Start4','Start5','Start6','Start7','Full0','Full1')) {
    lake build "Classification.Cubic.$name"
    if ($LASTEXITCODE) { throw "Build failed for $name" }
}
```

### 10진법의 여섯 위상 합류

[세 번의 빌림을 쓰는 증명](../../base10/notes/LeanDecimalTerminal.md)을 참조한다. `Classification.Decimal.interval`은 고정 이동량 e마다 임의로 멀리 떨어진 연속 370개 정수의 구간을 잡아, 그중 x+e가 3의 배수가 아닌 246개가 한 점에 모임을 보인다. 앞의 물리 구간 세 개에서 특정 여섯 지점에 도달하는 모든 경로에도 같은 합류점이 적용된다.

`Classification/Decimal/`에 모듈을 모았다. `Decimal.merge`는 여섯 지점에서 합류점까지, `Decimal.Window.fromWindow`는 10,000행 전부터 여섯 지점까지를 증명한다. 전체 판정 `Decimal.fromMarks`는 첫 세 블록을 통과한 모든 단위원 입력이 여섯 지점 중 하나에 도달한다는 `Decimal.ToMarks`와 (3,6) 합류를 가정한다.

### 10진법의 100행 단위 도달 하한

[도달과 복귀](../../base10/notes/LeanDecimalAscent.md)는 계수 2∼5에서 임의의 양의 100의 배수에 대한 도달 하한을 준다. 올림 차수가 2, 3, 4 이상인 경우 각각 3, 4, 11걸음의 지연을 처리한다. `Decimal.Ascend.retained`는 I=P−10000에 도달한 뒤 시각 I에서 적어도 I−225임을 증명한다. 이때 시각 I까지 P 미만이라는 상계가 필요하다.

`Decimal.fromBounds`는 첫 세 블록의 진입 범위, 마지막 블록의 상한, (3,6) 합류를 가정한다.

### 10진법 마지막 블록과 임의 길이의 구간

[영문 증명](../../base10/notes/LeanDecimalBands.md)과 `Decimal.longIntervals`를 참조한다. 각 e와 n에서 n보다 큰 a와 공통점 z를 잡을 수 있다. 이때 9가 a+e를 나누며 0≤t≤n, 3∤t인 모든 a+t가 z를 방문한다. 위치는 n에 따라 선택한다.

`Decimal.Cell.passage`는 계수 5 이하를 하나의 비용표로 처리한다. `Decimal.Cell.delay`는 그 표를 가정하며, 표 자체는 `Decimal.Cell.certified`로 증명했다. 작은 구간에 대한 10,000걸음 상계와 결합하면 `Decimal.arrival`이 두 진입 구간을 모두 처리한다. `Decimal.fromEntries`에는 `Decimal.EntryLaw`와 (3,6) 합류가 남아 있다.

### 10진법의 마지막 두 블록과 길이 하한

[구간의 길이와 재출발 증명](../../base10/notes/LeanDecimalGate.md)을 참조한다. `Decimal.wideIntervals`는 e와 n을 고정하면 n보다 큰 시작점 a와 폭 w≥n을 골라 w를 오른쪽 끝 자릿수의 9/10 이상으로 만들 수 있음을 보인다. 그 구간에서 x+e가 3의 배수가 아닌 모든 x가 공통점을 방문한다.

`Decimal.lastTwo`는 계수 3의 진입점 u가 Q+81h 이하거나 P−10^(h/2) 이상이면 마지막 두 블록에서 합류를 보인다. `Decimal.Restart.every`의 기초 사례는 시각 339까지 계산한 뒤 100행 단위 도달 정리에 연결한다. `Decimal.fromTwo`에는 앞의 두 블록과 (3,6) 합류가 남는다.

### 10진법의 마지막 세 블록과 계수 5의 남은 조건

[계수 4의 11단계 상계](../../base10/notes/LeanDecimalFour.md)와 `Decimal.tripleIntervals`는 선택한 단위원 합류 구간의 폭을 오른쪽 끝 자릿수의 18/5 이상으로 높인다. `Decimal.Grid.delayFour`는 계수 3에서 단위 속도 상계를 별도로 가정하지 않는다. `Decimal.lastThree`는 진입 범위가 u≤4Q+81h 또는 P≤u+10^(h/2)일 때 마지막 세 블록을 연결한다.

`Decimal.FifthWindow`는 충분히 큰 h에서 계수 5의 모든 허용된 단위원 진입에 대해 [3Q,3Q+P/10^8)에서 반복이 없다는 조건이다. `Decimal.fromFifth`는 이 조건과 (3,6)의 합류를 가정한다.

### 계수 5의 지연 상계와 한 번의 낮은 상태

[계수 5의 상계](../../base10/notes/LeanDecimalFive.md)를 참조한다. `Decimal.Grid.unitThree`와 `Decimal.Grid.unitFour`는 각각 한 구간 동안의 높이를 제한하고, `Decimal.GateBound.smallFive`는 계수 5의 진입 높이가 0.0061P 이하면 시각 0.20000001P까지 0.9P에 미치지 못함을 증명한다.

`Decimal.FifthDip`는 계수 5의 각 허용 입력에서 Q 이상 3Q 미만의 시각에 높이 1.061Q 이하인 상태가 한 번 존재한다는 조건이다. `Decimal.fromDip`는 이 조건과 (3,6)의 합류를 가정한다. 다음 단계는 시각 Q의 높이 분리와 큰 쪽의 조기 통과다.

### 10진법 단위원 전체의 합류

[영문 증명](../../base10/notes/LeanDecimalUnits.md)과 [Lean 정리](Classification/Decimal/Units.lean)를 참조한다. `decimalUnitIff`는 3이 x+e를 나누지 않으면 x와 y가 합류할 필요충분조건이 3이 y+e를 나누지 않는 것임을 증명한다. `decimalOne`은 이동량 0의 1번 강에 대한 판정이다. `Audit.decimalUnits`는 자릿수 합을 한 자리 덧붙이기로 명세한 경우에도 같은 판정을 보인다.

`Decimal.Lag.splitAtQ`는 [9R,Q)만 사용해 높이의 두 범위를 분리한다. 큰 쪽은 `Decimal.Early.jump`와 `highDip`으로 첫 반복을 강제한다. `Decimal.dip`가 완성되었고 `Decimal.fromThree`에는 (3,6) 합류만 남아 있다.

### 10진법의 나머지 3과 6에 대한 도달 정리

[새 도달 증명](../../base10/notes/LeanDecimalPairExit.md)과 `Decimal.PairCycle.exit`는 계수 0의 위상 6, 계수 1의 위상 3과 6을 한꺼번에 다룬다. 초기 시각과 높이에 각각의 조건이 있으며, 도달 목표는 임의의 양의 100의 배수다. 한 자리 올림의 예외는 100행 단위로 처리했다.

이 정리는 합류 증명에서 쓰는 하한이다. 상계와 위상 정렬, 정렬 뒤 공통점의 존재는 별도로 증명해야 한다.

### 10진법의 나머지 3과 6에 대한 상계와 첫 블록

[상계와 분리](../../base10/notes/LeanDecimalPairUpper.md)의 `PairCycle.longFloor`와 `PairCycle.late`는 작은 진입값에서의 상계, `PairCycle.quarter`는 끝자리가 2인 시각에 뒤처지는 비교 경로의 상계를 준다. `PairCycle.Front.separation`은 A=10^h이고 이동량이 A−9h+7인 국소 궤도에서, A²+v를 방문하고 v%9=3이면 v≤11h 또는 v≥A/10임을 증명한다. 시작값은 A+9h+7 이하이고 h는 충분히 크다.

다음에는 이동량 A−9h−1과 A−9h인 두 블록에 이 분리를 적용해 위상을 정렬한다.

### 10진법의 두 위상 정렬과 남은 동기화

[정렬 증명](../../base10/notes/LeanDecimalPairSort.md)과 [통합 정리](Classification/Decimal/PairCycle/Sort/Result.lean)를 참조한다. `Decimal.PairCycle.Sort.commonClock`는 두 위상에서 출발한 모든 허용된 국소 궤도가 같은 감소 시각과 같은 위상에 도달함을 증명한다. 이때 부호 있는 좌표 y는 경로별로 다를 수 있다.

`Sort.criterion`은 `Sort.Cofinal`을 가정한다. 이는 임의로 큰 h에 대해 `Sync (9*h) 1`이 성립한다는 조건이다. 이 조건은 뒤의 `Decimal.signedClocks`에서 증명했다.

### 부호 있는 동기화의 첫 기초 사례

[기초 사례 증명](../../base10/notes/LeanDecimalFirstSeed.md)에서 `PairCycle.Sync.seed`는 `PairCycle.Sort.Sync 9998 0`을 보인다. 시각 10950에서 허용되는 2059개 상태를 커널로 갱신해 시각 6849에서 9993 한 값에 도달한다. 중간 목록은 모두 증명에서 검증했다.

`Sync.boost`는 접두 구간 자릿수 합의 평균 상계를 사용한다. `Sync.secondRev`와 `Sync.reverseTower`는 두 번째 기초 사례와 이후 귀납에 필요한 역방향 상계다.

### 10진법 전체 판정 완료

[영문 증명과 의존 관계](../../base10/notes/LeanDecimalComplete.md), [최종 명제](Classification/Decimal/Complete.lean), [재귀 명세에 의한 판정](Audit.lean)을 참조한다. 모든 고정 이동량 e에서 x+e와 y+e가 양수이면 두 강이 합류할 필요충분조건은 두 이동값의 9와의 최대공약수가 같다는 것이다. `decimalCycles`, `decimalIff`, `decimalCount`, `decimalRepresentative`에 미해결 가정이 없다.

`Decimal.PairCycle.Sync.smallFinish`가 두 번째 기초 사례와 큰 척도에서 공통으로 쓰는 마지막 상계를 증명한다. `Sync.replay`가 작은 점화식을 복사하고 `Sync.cofinal`로 임의로 큰 척도를 얻었다. `Decimal.signedClocks`가 이전의 `Sort.Cofinal` 가정을 증명해 `decimalThree`로 (3,6) 순환 전체를 합쳤다. 아래의 검사는 이 최종 결과들과 조건부 중간 정리를 모두 포함한다.

### 6진법 네 도달 하한 통합

[36행 도달 정리](../../base06/notes/LeanSixExit.md)와 [Lean 명제](Classification/Six/Exit.lean)를 참조한다. `Six.exit`는 비교 위상 집합 {1,4}의 계수 1·2와 {2,3}의 계수 2·3을 한 정리로 처리한다. 36의 배수 E를 목표로 하고 초기 시각 i와 높이 x가 i≤E, i+1≤x+c이면 시각 E 이내에 E 이상에 이른다.

`Six.Path`는 도중에 음수가 되지 않는 정확한 비교 경로다. 이후 상계와 첫 통과 시각을 구하는 데 이 경로를 사용한다.

### 6진법의 상계와 공통 경계 환원

[영문 증명](../../base06/notes/LeanSixReduction.md)과 `Six.Sort.reduction`은 고정된 이동량 e와 임의의 초기 범위 n에서, 충분히 큰 m을 이용해 법 5의 비영 시작점들을 공통 경계에 보낸다. 경계에서의 이동량은 d=6^m−5m−4, 진입 오프셋은 u≤6(m+1), u+d의 나머지는 1 또는 4다. 각 나머지에 여러 오프셋이 남을 수 있다.

`Six.Sort.criterion`은 임의로 큰 m에서 이 오프셋들이 주어진 접미부 안에서 공통점을 지난다는 `LocalMeeting`을 가정한다. 다음 단계는 계수 4의 첫 통과 시각과 두 대표의 합류다.

### 6진법의 첫 통과와 두 출발점

[영문 증명](../../base06/notes/LeanSixLaunch.md)과 [환원 정리](Classification/Six/Fast/Launch.lean)를 참조한다. `Six.Fast.six`는 계수 4∼7, 0이 아닌 모든 위상에서 36의 배수인 양의 T에 대해 시각 0∼2의 임의의 비음수 진입으로부터 시각 T+2까지 6T에 도달함을 증명한다.

[셀 비용 증명](../../base06/notes/LeanSixCells.md)으로 `Six.Fast.delay`를 증명했다. `Six.Fast.signatures`와 `Six.Fast.launch`에 지연 가정이 남아 있지 않다. `Six.Fast.criterion`에는 h=6^l+11인 임의로 큰 척도에서 (Q,9)와 (2Q+1,11)에 해당하는 실제 궤도가 접미부를 떠나기 전에 만난다는 `Six.Fast.Join`만 남았다. `Six.Unit.speed`는 계수와 위상 라벨이 모두 1 또는 모두 2일 때 h≥38, 초기 높이 ≤20h인 비교 경로의 높이가 시각 j≤6^h에서 j+2·6^(h−8)+4 이하임을 보인다.

### 6진법 계수 3, 위상 1

[정확한 궤도의 비용표](../../base06/notes/LeanSixOne.md)와 [One.window](Classification/Six/One/Window.lean)에서 h≥10, 초기 높이 <6^(h−6), 출력 시각 ≤6^(h−1)+6^(h−6)일 때 6^h 미만임을 보였다. 이 정리는 비음수 구간마다 실제 등식과 위상 1을 요구한다. SixWindows의 II에 해당한다. III는 다음 절의 격자 비교로 증명했다.

### 6진법의 세 시간 구간

[여덟 단계의 격자 비교](../../base06/notes/LeanSixGrid.md)에서 계수 3과 라벨 2의 통과를 입력 시각 2P/9까지 배제했다. [Six.windows](Classification/Six/Windows.lean)는 세 구간을 모두 포함한다. h≥88이고 진입 높이가 6^(h−18) 이하일 때 I과 III은 상계 경로를, II는 위상 1의 정확한 경로를 다룬다. `Six.Fast.Join`은 아래의 `Signed.Closing`으로 환원된다.

### 6진법 두 번째 통과와 도달 하한

[영문 증명](../../base06/notes/LeanSixHalf.md)과 [Half.second](Classification/Six/Half/Second.lean)를 참조한다. h≥96일 때 (Q,9)에서 시작한 경로의 다음 재설정은 2Q+P/6^7보다 늦고 7Q/2+1 이하다. 직후 높이는 5h+3 이하이고 정규화한 위상은 2이다. `Half.pair`와 `Half.twoThirds`는 뒤에서 쓰는 세 도달 하한도 증명한다.

### 6진법의 마지막 부호 점화식

[진행 경로](../../base06/notes/LeanSixRows.md)와 [조건부 최종 판정](Classification/Six/Signed/Reduction.lean)을 참조한다. `Rows.pair`는 두 대표가 마지막 행에 정규화 위상 3으로 들어감을 보인다. `Signed.entry`에서 역방향 시계로 바꾸면 두 입력이 모두 위상 1이다. `Signed.criterion`은 임의로 큰 l에서 h=6^l+11일 때 `Signed.Same (5*h) 1 0 1`을 요구한다. 이 조건은 `Signed.closingLaw`로 증명했다.

### 6진법의 전체 판정

[영문 증명](../../base06/notes/LeanSixComplete.md)의 마지막 귀납은 `Signed.base`에서 시작한다. `Signed.anchorSync`는 지수 (6^259−1)/5에서 필요한 동기화를 증명한다. 이어 `Signed.grow`에서 다음 지수로의 전이와 55를 더한 최종 매개변수를 함께 다룬다. `Signed.closingLaw`와 기존 환원으로 [senaryIff, senaryCount](Classification/Six/Complete.lean)를 얻었다. `Audit.senary`에는 공통 자릿수 재귀식만 남는다.

### 7진법의 정확한 첫 통과

[영문 증명](../../base07/notes/LeanSevenExit.md)과 [Seven.firstPassage](Classification/Seven/Exact.lean)를 참조한다. h≥8, P=7^h, i≤x<7^(h−4)일 때 계수 1의 비교에서 두 위상의 첫 통과는 각각 (P−228,P+4), (P−186,P+8)이다. `Seven.exit`은 계수 1과 2에서 49의 배수인 임의의 목표까지 도달을 보장한다. 계수 3의 시간 구간은 아래의 격자 비교에서 처리한다.

### 7진법 계수 3에서의 지연

[영문 증명](../../base07/notes/LeanSevenWindow.md)과 [Seven.Grid.window](Classification/Seven/Grid/Route.lean)를 참조한다. h≥89에서 초기 높이가 4P/343+P/7^19 이하면 입력 시각 2P/7+P/7^5까지 통과할 수 없다. 이 정리는 임의의 시각에서 시작하는 상계 경로에도 적용한다. 네 블록의 연결은 아래의 전체 판정에서 처리한다.

### 7진법 마지막 올림과 세 블록 환원

[영문 증명](../../base07/notes/LeanSevenTerminal.md)에서 h=7^l−300l을 택한다. `Seven.Terminal.meet`와 `placement`는 마지막 블록의 두 출구를 한 걸음 차이로 합친다. [조건부 환원](Classification/Seven/Terminal/Reduction.lean)의 `Seven.Transfers`는 앞선 세 블록의 범위 전달을 뜻한다. `Seven.Early.trigger`와 `Seven.Late.force`는 각각 계수 3의 큰 초기 입력과 계수 2의 늦은 진입에 대한 통과를 보장한다.

### 7진법 전체 판정

[영문 증명](../../base07/notes/LeanSevenComplete.md)과 [최종 정리](Classification/Seven/Complete.lean)를 참조한다. `Seven.Rows.transfers`는 모든 충분히 큰 척도에서 블록 4, 3, 2의 출구가 다음 입력 범위를 만족함을 보장한다. `septenaryCycles`, `septenaryIff`, `septenaryCount`에는 추가 합류 가정이 없다. `Audit.septenary`에서도 법 3의 배수 여부에 따른 판정을 확인한다.
