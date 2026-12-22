# 4진 디지털 강 Lean 4 증명

## 결과와 검사

Lean 4.19.0 코어만 사용한다. 이 폴더에서 PowerShell `./check.ps1`을 실행한다.
`lake build`, `lake env lean Check.lean`, `lake env lean Audit.lean`을 거쳐
55개 공리 보고를 검사하고 `axioms.txt`에 저장한다. 첫 빌드에는 수 분이 걸릴 수 있다.

- `Quaternary.exactClasses`는 **R(4) = 2**를 증명한다. 모든 양수의 강은 1 또는 3의 강과
  합류하고 두 강은 서로 만나지 않는다. `Quaternary.statement : GDRC4`는 법 3에서
  두 배 궤도가 만난다는 조건이 양수의 합류와 동치임을 증명한다.
- `Quaternary.driftStatement`는 모든 자연수 d에 대해 T_d(x) = x + s₄(x) + d를 다룬다.
  d가 양수이면 0에서도 출발할 수 있다. 허용된 두 시작점 x, y의 강이 만나는 것과
  x+d, y+d가 둘 다 3의 배수이거나 둘 다 3의 배수가 아닌 것은 동치이다.
  `Quaternary.driftCompatible`은 같은 조건을 이동된 두 배 궤도로 나타낸다.
- `Audit.lean`의 `QuaternaryAudit.drift`와 `QuaternaryAudit.exactTwo`는 자릿수 합을
  한 자리 덧붙이기로 명세하고, 각 항에서 다음 항을 만드는 반복으로 결론을 다시 표현한다.
- `Quaternary.bounds`는 앞선 원고의 2 ≤ R(4) ≤ 3을 독립적으로 제공한다.
- `Quaternary.pigeonhole`은 임의의 양의 시작점 네 개 중 서로 합류하는 둘이 있음을 증명한다.
- `Quaternary.zeroClass`는 법 3에서 0인 모든 양수가 서로 합류함을 증명한다.
- `Quaternary.pairCriterion`은 R(4) = 2가 임의로 큰 r에서 Xᵣ과 Xᵣ+1이 만난다는
  조건과 동치임을 증명한다. `Quaternary.criterion`은 법 3에서의 두 배 궤도 조건과
  합류의 동치가 이 단일 쌍 조건과 동치임을 증명한다.

`TwoCover`는 두 대표로 덮인다는 뜻이며
하한과 결합해 R(4) = 2를 나타낸다. `ThreeCover`는 세 대표로 덮인다는 뜻이다.
공리는 `propext`, `Classical.choice`, `Quot.sound` 범위 안에 있다.

## 일반 시계의 환원 정리

`../../all_bases/papers/BeyondTernaryRivers/BeyondTernaryRivers.tex`의 4진법 주정리와 §9의 단일 쌍 귀결을 다룬다.
§9.1 이후의 추가 필요조건은 범위 밖이다. 5진법 프로젝트의 증명 구조를 재사용했고
다른 프로젝트의 빌드 결과나 외부 라이브러리를 사용하지 않는다. 파일은 `Quaternary/` 기준이다.

1. `Descent.lean`에서 원고대로 k₀=250, kᵣ₊₁=4^kᵣ, Lᵣ=3kᵣ−1을 쓴다.
   `Base.lean`에서 L₀=749일 때 시각 16384의 [−374,1188]이 시각 9871에서
   {314,492,511}에 들어간다. `Collapse`의 출력은 인덱스 0,1,2를 쓰는 함수이다.
2. `Seeds.lean`은 역방향 비교의 계수 0,1,2를 유한 전파로 처리한다.
   `Coeff.lean`의 계수 증가로 바닥 1024에서 계수 6의 상계 4^247을 얻는다.
   `Period.lean`은 고정 비용별 실제 도달 집합과 매시각 재진입을 다룬다.
   바닥 40과 96에 대해 길이 256 및 1024를 검사하고 `Forward.lean`에서
   모든 p ≥ 4에 대해 피크 ≤ 4^(3p)와 지수 6p+1 이상에서 복귀를 증명한다.
3. `Repair.lean`은 자리올림 경계의 예외를 C+7 이내에서 직접 처리한다.
   `Guard.lean`에서 k ≤ 1023에 대한 묶음 검사와 이후의 희소 접두 논증을 연결한다.
   `Cap.lean`은 깊이 6의 실제 도달 집합에서 출발해 길이의 7/8 상계를 얻는다.
4. `Induction.lean`의 `signed`는 모든 척도에서 두 매개변수의 출력이 최대 세 개임을
   증명한다. `Active.lean`은 시각 1, 변위 0인 작은 예외를 물리적 행 4까지 추적한다.
   `Blocks.lean`에서 첫 두 구간을 통과한다.
5. `Targets.lean`은 실제 위치와 세 인공 시작점을 정확히 같은 수만큼 전진시킨다.
   법 3에서의 갱신은 일대일이므로 세 인공 시작점이 서로 다른 출력을 차지한다.
   이로부터 `Prefix.lean`의 `prefixTargets`가 각 척도에 대해 N까지 모든 시작점을
   Xᵣ, Xᵣ+1, Xᵣ+2로 덮는다. Xᵣ = N+5A²이며 N은 자릿수 1을 d개 쓴 수에
   4^(2h+2)를 곱한 값이다. Xᵣ ≡ 1 (mod 3)이다.
6. `Phases.lean`과 `Criterion.lean`이 전역 대표 수의 상한과 쌍 조건을 증명한다.

## 두 칸씩 진행하는 시계의 합류 증명

`../papers/BaseFour.tex`의 주정리를 형식화했다. 아래 파일들은 `Quaternary/Stride/`에 있다.
기존 일반 시계의 정리와 구분하려고 새 시계에는 `Quaternary.Stride`를 사용한다.
일반 시계의 계수 7까지 확장하는 부분은 `Quaternary.Ordinary`에 있다.

1. `Core.lean`은 ρ(i)=s₄(2i), L(n)=4ⁿ/2와 보수 관계를 정의한다.
   `Seeds.lean`에서 바닥 768의 계수 0, 1, 2에 대해 각각 1121, 1538, 6199를 얻었다.
   계수 3의 상계는 4²²로 완화하고 계수 6의 상계 4²³³을 유도했다.
   `Power.lean`은 위상 2를 조건으로 한 계수 1과 위상 제한이 없는 늦은 진입을 처리한다.
   늦은 진입에는 L(6p+3)을 쓴다.
2. `Guards.lean`은 1≤k≤1023의 자리올림을 구간별 변위 상계로 한 번에 처리한다.
   `Guard.lean`은 1024부터 접두 숫자 4, 6, 9, 12 중 하나와 계수 1의 역방향 비교를 쓴다.
   `Repair.lean`과 `Return.lean`에서 위상 1의 홀수 시각 복귀를 얻는다.
   `Cap.lean`은 깊이 6의 끝점 상계 21에서 시작해 원고의 5/8 상계를 증명한다.
3. `Base.lean`은 K=749에서 시각 16384의 [−374,1121] 중 위상 2인 498개 입력이
   시각 10354에서 735가 됨을 검증한다. `Sharp.lean`은 준비 구간 첫 4²³회에 대한
   상계로 초과분을 7k 이하로 제한한다. `Induction.lean`의 `signed`는
   모든 r에서 (3aᵣ−1,0), (3aᵣ₊₁−2,1)의 위상 2 입력이 각각 하나의 출력으로 합류함을 증명한다.
4. `Repeat.lean`은 위상 1에서 한 행을 반복함을 보인다. `Limits.lean`은 양의 좌표에
   4h 피벗을 적용해 5h로 제한한다. `Local.lean`의 `localSync`는 남은 두 위상이
   각자 B+1, B회 만에 같은 물리적 위치에 도달함을 증명한다.
5. `Seven.lean`과 `Traverse.lean`은 일반 시계에서 계수 7까지의 역방향 상계를 사용한다.
   음수의 크기를 남은 행 수로 제한하는 불변식으로 마지막 행의 부호를 정한다.
   `Choice.lean`은 P = U·4^(τ−1)−1로 접두 숫자를 직접 골라 11개 구간을 전진한다.
   `Join.lean`의 `joinPair`는 X=(16P+5)A²에서 시작한 강의 11A+B+1번째 항과
   X+1에서 시작한 강의 11A+B번째 항이 같음을 보인다. `Drift.lean`은 일반 시계의
   `localTargets`와 이 등식을 결합하여 임의의 고정 드리프트 d에 대한 주정리를 증명한다.

## 유한 후보 재생성

생성 파일을 함께 저장한다. 빌드에는 Python이 필요 없다. 원하는 경우 Python 3.10 이상으로
`python masks.py`, `python reverse.py`, `python forward.py`, `python guards.py`,
`python -B lag.py`를 실행해 재생성할 수 있다. 새 시계의 생성 파일 23개는
`python stride_reverse.py`, `python stride_forward.py`, `python stride_guards.py`,
`python stride_masks.py`에서 재생성한다. 단언문을 켜고 표준 라이브러리를 사용한다.
생성한 중간 값과 상태 집합이 필요한 모든 전이를 포함하는지는 Lean 커널이 증명한다.
