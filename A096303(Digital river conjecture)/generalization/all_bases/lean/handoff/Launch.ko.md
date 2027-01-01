# 지연 출발과 실제 블록 진입

## 완료 범위

첫 단계에서 `Classification.General.Physical.eventual_reach`까지 검증했다. 주어진 행과 공통 조기 도달 조건에서 충분히 큰 높이를 택하면, 앞 블록의 진입 검사에 실패한 경로는 현재 블록에서 절단 시각 뒤에 정지한다. 결론은 `Physical.Exits.reach` 필드와 같다. `Exits` 전체나 분류 정리의 무조건 증명은 아직 아니다.

아래 파일은 모두 `Classification/General/`에 있다. 정리명에서 공통 접두사 `Classification.General.`은 생략했다.

| 파일 | 사용할 정리와 역할 |
| --- | --- |
| `LeftLaunch.lean` | `LeftLaunch.first_hold`, `Physical.exits_left`가 왼쪽 진입 뒤 첫 정지를 증명한다. 높이 24 이상과 군별 폭의 상한이 필요하다. |
| `WaitLevel.lean`, `WaitChain.lean` | `WaitLevel.Ready.wait`, `WaitLevel.InWait.chain`이 기준점이 바뀌어도 그 점의 차수에 따른 부족량을 제어한다. |
| `ChangingShift.lean`, `MultipleShift.lean` | `ChangingShift.clock`, `MultipleShift.offset_order`, `MultipleShift.coefficient`, `MultipleShift.close_for_boost`가 이동량을 줄일 시각과 증가 계수를 준다. |
| `FreeTail.lean` | `FiniteEntrance.FirstEntry.free_tail`, `FiniteEntrance.GroupAt.free_tail`이 작은 도착 오프셋 또는 정지 없는 비교 구간을 준다. `FiniteEntrance.FirstEntry.zero_mark`, `zero_fresh`는 0번 블록의 첫 정지와 오른쪽 진입을 처리한다. |
| `DelayGrid.lean` | `Launch.Early.delay_plan`, `Launch.GridStart.change`, `Launch.DelayPlan.watched`가 한 칸 또는 두 칸의 지연을 고정 차수까지 줄인다. `AlignedLaunch.lean`의 `Launch.Kit.propagate`와 `CellLaunch.lean`의 `Launch.Kit.fast`를 쓴다. |
| `DelayEndpoint.lean` | `Launch.DelayPlan.top`, `short`, `forces_at_cut`, `two_end`가 각각 전체 종점, 한 칸 앞 종점, 마지막 공통 출발로 인한 모순, 2번 블록의 폭 1 상계를 준다. |
| `Reach.lean`, `DelayReach.lean` | `Physical.reached_or_mark`에 2번 블록의 `two_end`와 그 위의 `Physical.ordinary_end`를 적용했다. 고정 배치는 `Physical.exits_reach`, 균일한 높이 하한은 `Physical.eventual_reach`를 쓴다. |

## 남은 가정과 사용법

- `Physical.eventual_reach hr covered early feed`에는 `hr : r ∈ Obstruction.rows`, `covered : Requests.Covered r D`, `early : Launch.Early r.b D.C (Physical.AllPhases r)`, `feed : Physical.Feed F`가 필요하다. 특히 공통 계수에서 모든 군의 조기 도달 조건은 별도 증명 대상이다.
- `Feed F`는 모든 군에서 1번 블록의 왼쪽 폭이 1 이상이고, 나머지 `1 < j < r.J`에서는 `j+1` 이상이라는 조건이다. 폭이 `Physical.maxLeft`와 같으면 `Physical.feed_of_maxLeft`를 쓴다. `exits_left`용 폭 상한은 따로 확인해야 한다.
- 반환된 높이 하한 외에 실제 배치 `BridgeBoundary`, 허용 시작점 `Permitted`, `entryCutoff < h`, 시작점의 음의 위상 합동식이 필요하다. `N`은 진입 검사 계수이고 `DelayPlan`의 고정 차수와 구별한다.
- `P=b^h`, `Q=b^(h-1)`, `R=b^(h-2)`다. 2번 블록의 자유 구간은 `Q+R`에서 시작한다. `Launch.Free.remove_top`으로 시계에서만 `Q`를 제거할 때 마지막 입력의 비음수성 `0 ≤ X (P-1)`을 잃지 않는다. `GroupAt.free_tail`의 군은 마지막 정지 **다음** 군이다.
- `Launch.delayCutoff b L`은 고정 차수 `L`과 두 칸짜리 최종 오차를 포함한다. `short`는 `P-Q`에서 차수 `h-1`의 `WaitLevel.Close`와 부족량 `3H/2` 상계를 함께 준다. 이 정리만으로 `H+o(h)`를 주장하지 않는다.

## 재검증

Windows PowerShell에서 저장소 루트 기준으로 실행했다. 선행 모듈의 `.olean`이 이미 있는 상태에서 대상 파일만 컴파일했다.

```powershell
Set-Location generalization/all_bases/lean
$env:LEAN_NUM_THREADS='1'
lake env lean -o .lake/build/lib/lean/Classification/General/DelayGrid.olean Classification/General/DelayGrid.lean
lake env lean -o .lake/build/lib/lean/Classification/General/DelayEndpoint.olean Classification/General/DelayEndpoint.lean
lake env lean -o .lake/build/lib/lean/Classification/General/DelayReach.olean Classification/General/DelayReach.lean
@'
import Classification.General.DelayReach
open Classification.General Launch Physical
#print axioms GridStart.change
#print axioms DelayPlan.watched
#print axioms DelayPlan.top
#print axioms DelayPlan.short
#print axioms DelayPlan.forces_at_cut
#print axioms DelayPlan.two_end
#print axioms feed_of_maxLeft
#print axioms exits_reach
#print axioms eventual_reach
#check eventual_reach
'@ | lake env lean --stdin
```

세 모듈에 경고가 없었고 위 공리 검사는 모두 `propext`, `Classical.choice`, `Quot.sound`만 보고했다. 전체 빌드와 커밋은 하지 않았다.

## 후속 증명 · 마지막 두 블록

[FinalBlock.lean](../Classification/General/FinalBlock.lean)의 `Physical.exits_finalBlock`은 1번 블록의 허용 진입에서 0번 블록의 `FreshMark`를 얻는다. 입력은 실제 배치와 시작점 조건, `Uniform` 및 [LaunchAt](../Classification/General/LastWidths.lean)이다. `Uniform`은 `Prices.uniform`, `LaunchAt`은 `Launches.eventual`이 충분히 큰 높이에서 공급한다. 여기서부터는 `./check-general.ps1 -Threads 2`로 함께 검사한다.

- [좁은 왼쪽 진입](../Classification/General/LeftLaunch.lean)은 기존 피벗 계산에 폭 0을 넣는다. 실제로 필요한 오프셋이 $3H/2$ 이하이므로 첫 정지는 시계 0 또는 1에서 발생한다. $2H$까지 보았던 손증명의 시계 2 예외를 따로 다룰 필요가 없다.
- [정지 뒤 한 칸 어긋난 시계](../Classification/General/ZeroAfter.lean)에서 `FirstEntry.after_one`은 다음 정지가 없다면 시계를 끝까지 연장할 수 있음을 보인다. 한 번 정지한 뒤에는 물리적 반복 번호가 $P$여도 시계는 $P-1$일 수 있다. [FreeTail](../Classification/General/FreeTail.lean)의 `mark_of_clock_hold`는 시계로 판정해 이 마지막 입력도 놓치지 않는다.
- `FirstEntry.narrow_fresh`는 공통 조기 도달로 두 번째 정지를 얻는다. `FirstEntry.extra_fresh`는 오프셋 $Q+3H/2$까지 허용하되 첫 정지 다음 군에서 $C-1$의 조기 도달을 사용한다. 시계 $P-Q$에서 계수 $C$로 돌아온다.
- [FinalArrival](../Classification/General/FinalArrival.lean)은 두 번째 정지에 실패한다면 1번 블록의 마지막 정지가 시계 $R$ 뒤에 있고 마감 안에 들어와야 함을 보인다. 행의 시간 부등식이 이 정지의 유일성과 오른쪽 진입 배제를 준다. `GroupAt.arrival_next`는 다음 블록의 정지 횟수와 무관하게 다음 진입 군을 식별한다.
- 마지막으로 왼쪽 폭이 1 이하면 시계가 $R$을 넘지 못한다. 폭이 2 이하이고 다음 군이 낮은 계수를 지원하면 지연 두 칸으로 충분하다. 그 밖의 경우 두 번째 후속 군의 낮은 계수와 0번 블록의 추가 왼쪽 진입을 이용한다.

## 다음 작업

[HoldTest.lean](../Classification/General/HoldTest.lean)에서 `HoldTest.exits`가 네 필드를 조립한다. 실제 배치에서 남은 조건은 `filter` 하나다. 11~127은 [정지 이후 군의 두 끝점](Post.ko.md)과 수치 자료를 조립했다. 이 범위는 [조기 도달](Early.ko.md)을 결합해 완결했다. 128~256의 [출발 조건과 정지 시각](Pre.ko.md)도 증명했다. [남은 세 조건](../Classification/General/PreLocal.lean)은 빠른 통과 실패, 단위 직선의 예외 집합과 마지막 갱신의 가능한 값에 관한 것이다.
