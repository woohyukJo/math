# 속도 b의 직선 계수 하한 인계

이 문서의 기준 폴더는 `generalization/all_bases/lean`이다. 일반 증명 파일은
`Classification/General`, 네이티브 판정에 의존하는 파일은 `Classification/Native`에 있다.

## OrderedCharge 완료 범위

- `OrderedWeight.lean`, `OrderedGrowth.lean`, `OrderedWide.lean`, `OrderedStep.lean`, `OrderedPath.lean`에서 위상과 일의 자리별 유한 부등식으로 실제 점프와 전체 경로를 제한했다. 큰 점프는 `wide_of_size`로 모든 $b\ge 11$에서 처리한다.
- `OrderedCarry.lean`, `OrderedLoss.lean`, `OrderedMargin.lean`에서 올림 손실과 양의 여유를 증명했다. `OrderedCharge.lean`의 `Classification.General.OrderedCharge.Certificate.coefficient`는 `Threshold b D.A j`와 `LinePortion.Realizes b c 1 (Matched.Group r g)`에서 $D.p-j+1\le c$를 준다.
- `OrderedCheck.lean`의 `check_sound`, `checked_lower`가 실행 가능한 증서 검사와 위 정리를 연결한다. `OrderedExample.lean`의 `Example31.requested`는 31진법 대표값 10의 하한 5를 직접 검증한다.

## 실제 표

`OrderedBatch.lean`의 `OrderedCharge.Batch.Speeds r d`는 해당 행의 **모든 그룹**에서 입력된 속도 하한이 성립한다는 명제다. `OrderedJobs.lean`, `OrderedSmall1.lean`부터 `OrderedSmall6.lean`, `OrderedDirect.lean`, `OrderedRoster.lean`은 커널 전용이다.

|구분|행|그룹|사용할 정리|
|---|---:|---:|---|
|작은 표|59|95|`Classification.General.OrderedCharge.Batch.kernel_speed`|
|큰 표|1,038|3,679|`Classification.Native.OrderedCharge.large_speed`|
|일의 자리 소계|1,097|3,774|`Classification.Native.OrderedCharge.covered`, `from67`|
|공간 블록|45|122|`Classification.Native.Block.missing_speeds`|
|합계|1,142|3,896|`Classification.Native.Block.all_speeds`, `speed_by_key`|

`Batch.missing`은 일의 자리 검사에서 공간 블록 검사로 넘긴 키 목록이다. 11~22진법 21행과 23~66진법 24행이다. 원래 탐색에서 얻은 증서의 범위이며 다른 증서의 존재를 배제하지 않는다.
`Native/OrderedSearch.lean`은 큰 표를 행마다 한 번 복원한다. `OrderedPart1.lean`부터 `OrderedPart4.lean`에서 행별 `native_decide`를 사용하고 `OrderedData.lean`에서 합친다. [BlockData](../Classification/Native/BlockData.lean)에서 `Batch.remaining`에 속하는 행의 `Speeds`를 증명하고 두 결과를 합쳤다.

직접 빌드와 `#print axioms`를 확인했다. `Batch.direct_count`, `large_count`, `remaining_count`, `remaining_keys`, `needed_count`는 공리 없음, `kernel_speed`는 표준 세 공리, `covered`와 `reduction`은 여기에 `Lean.ofReduceBool`이 추가된다. 네이티브 묶음은 병렬 실행 시 각각 202~262초였다. 기존 행 자료와 새로 컴파일한 원본 C 탐색을 대조해 생성 파일 12개 152,530바이트가 일치했다. 행 자료 자체의 전체 재생성은 이 작업에서 반복하지 않았다.

## 공간 블록 검사

`BlockGraph.lean`, `BlockWeight.lean`, `BlockLoss.lean`, `BlockJump.lean`, `BlockLift.lean`, `BlockStep.lean`, `BlockPath.lean`을 경고 없이 직접 빌드했다. 네임스페이스는 `Classification.General.Block`이다.

- `Graph.all_edges`는 유한 탐색 밖의 음수 이동과 첫 지불로 끝나는 이동을 처리한다. `Graph.local_step`은 한 시각 행의 중간에서 시작하는 경우도 포함한다. `Slot`은 그룹 수가 진법을 나눌 때 위상 제약을 적용한다.
- `mass_bound`는 전체 거듭제곱 구간에서 식 (4)의 손실을 제한한다. $G=\mathrm{geom}\ z\ b$, $T=b^{b-1}$, $F=(G-T)(G^2-T^2)$이면 손실률은 $T^3/F$ 이하이다. 임의의 접두 구간에 대한 식 (4) 전체는 증명하지 않았다.
- `Graph.step`, `Graph.charge`, `Graph.path`는 식 (5)를 실제 정확 경로에 합산한다. `Graph r g D`와 `JumpBounds r.b D`는 이 단계의 가정이며 아래에서 각각 검사한다. 두 번째 큰 점프 조건은 $W+3b\le b^k$와 길이 $3b$의 유리수 검사로 충분하다. 이 정리들의 공리는 `propext`, `Classical.choice`, `Quot.sound`뿐이다.
- 기존 `../notes/comparison/block_potentials.c`로 전방 그래프 60개를 시험했다. 활성 노드 21,347,639개, 검사 전이 474,512,653개였다. 24개는 $k=3$, 36개는 $k=4$이고 그중 22개는 슬롯 위상을 제한한다. 강화된 큰 점프 조건과 목표 속도 식을 유리수로 대조했다.

`Graph.coefficient`는 `Graph.path`에 `Witness.endpoints`, `GridContinuity.forward`, `mass_bound`를 연결한다. 공간 블록 수는 $b^n$, 시각 격자는 $b^{n+k-1}$이다. 목표 속도 계수가 $a+1$이면 $c\le a$를 가정하고

$$
(F-T^3)\,D.C\,(b-1)^a T^{k-1} > F\,b^a D.S\,G^{k-1}
$$

의 여유로 양 끝의 누락 질량을 흡수한다.

1. [유한 검사기의 건전성](../Classification/General/BlockCheck.lean)은 임의의 표에 대한 순서 조건과 간선 부등식에서 `Graph`를 얻는다. [후보 생성](../Classification/General/BlockSearch.lean)이 잘못된 표를 내도 검사를 통과해야만 사용할 수 있다.
2. [적용 범위](../Classification/General/BlockCover.lean)의 `scalar_checks`와 `groups_checked`는 큰 점프 조건, 계수 여유, 진법과 대표값, 그룹별 위상 제약을 커널에서 확인한다. 60개 그래프가 45행 122그룹의 모든 요청을 덮는다.
3. [보조 배열](../Classification/Native/BlockArrays.lean) 및 12개 묶음의 순서·간선 검사는 `native_decide`를 쓴다. C 프로그램은 매개변수 탐색에만 쓰이며 합류 정리는 그 실행 결과를 공리로 받지 않는다.
4. [최종 결합](../Classification/Native/BlockPost.lean)은 11~127진법의 높이와 속도 자료를 모두 공급한다. [폭 3의 끝점](Post.ko.md)은 이후 단계에서 조기 도달과 검사된 자료로부터 유도했다. [조기 도달](Early.ko.md)도 양쪽 비교 방법을 결합해 확인했다.

## 재검사 명령

의존 모듈을 갖춘 상태에서 PowerShell로 실행한다. 첫 명령은 기존 일의 자리 검사와 높이 상계까지 확인하므로 새 환경에서는 오래 걸릴 수 있다.

```powershell
./check-blocks.ps1 -Jobs 3 -Refresh
./check-blocks.ps1 -Status
./check-blocks.ps1 -Parts '00,01' -Jobs 2
./check-blocks.ps1 -Jobs 3
```

`-Parts`는 선택한 묶음만 계산하며 전체 결합을 검사하지 않는다. 마지막 명령은 입력 소스, 컴파일 결과, Lean 버전과 출력이 일치하는 블록 묶음을 재사용한 뒤 전체 결합을 다시 검사한다. 새 매개변수 생성이 필요하면 [생성기](../../notes/comparison/emit_blocks.py)를 `--check`로 실행해 기존 파일과 대조한다.
