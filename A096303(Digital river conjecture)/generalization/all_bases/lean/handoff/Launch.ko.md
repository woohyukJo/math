# 지연 출발과 실제 블록 진입

## 완료 범위

`Classification.General.Physical.eventual_reach`까지 검증했다. 주어진 행과 공통 조기 도달 조건에서 충분히 큰 높이를 택하면, 앞 블록의 진입 검사에 실패한 경로는 현재 블록에서 절단 시각 뒤에 정지한다. 결론은 `Physical.Exits.reach` 필드와 같다. `Exits` 전체나 분류 정리의 무조건 증명은 아직 아니다.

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

## 다음 작업

사용자 요청에 따라 `Physical.Exits.finalBlock` 조립은 시작하지 않고 멈췄다. 재개 시 `EntranceChain.md` §3의 1번 블록을 왼쪽과 오른쪽 진입, 정지 횟수로 나누고 `FirstEntry.free_tail` 또는 `GroupAt.free_tail`을 적용한다. 0번 블록의 오른쪽 진입에는 `FirstEntry.zero_fresh`를, 추가 왼쪽 진입에는 `CenteredCells.md` §6.1의 낮은 군에서 `DelayPlan.forces_at_cut`을 검토한다. 후자는 큰 군으로 위상 허용 범위를 넓힐 수 있고 마지막 구간의 공통 계수 `Kit`이 있을 때 쓸 수 있다. `Exits.filter`와 행별 입력 검증도 이 작업의 범위 밖이다.
