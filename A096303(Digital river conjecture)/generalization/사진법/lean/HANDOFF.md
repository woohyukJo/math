# 4진 디지털 강 Lean 4 증명

## 결과와 한계

Lean 4.19.0 코어만 사용한다. 이 폴더에서 PowerShell `./check.ps1`을 실행한다.
`lake build`, `lake env lean Check.lean`, `lake env lean Audit.lean`을 거쳐
31개 공리 보고를 검사하고 `axioms.txt`에 저장한다. 첫 빌드에는 수 분이 걸릴 수 있다.

- `Quaternary.bounds`는 1의 강과 3의 강이 만나지 않고, 세 양의 정수의 강이 모든
  양의 시작점을 덮음을 증명한다. 따라서 2 ≤ R(4) ≤ 3이다.
- `Quaternary.pigeonhole`은 임의의 양의 시작점 네 개 중 서로 합류하는 둘이 있음을 증명한다.
- `Quaternary.zeroClass`는 법 3에서 0인 모든 양수가 서로 합류함을 증명한다.
- `Quaternary.pairCriterion`은 R(4) = 2가 임의로 큰 r에서 Xᵣ과 Xᵣ+1이 만난다는
  조건과 동치임을 증명한다. `Quaternary.criterion`은 법 3에서의 두 배 궤도 조건과
  합류의 동치가 이 단일 쌍 조건과 동치임을 증명한다.
- `Audit.lean`은 자릿수 합을 한 자리 덧붙이기로 명세하고, 이전 항에서 다음 항을
  만드는 반복으로 같은 상하한 및 단일 쌍 조건을 다시 표현한다.

R(4)가 2인지 3인지는 아직 정해지지 않았다. `TwoCover`는 두 대표로 덮인다는 뜻이며
하한과 결합해 R(4) = 2를 나타낸다. `ThreeCover`는 세 대표로 덮인다는 뜻이다.
공리는 `propext`, `Classical.choice`, `Quot.sound` 범위 안에 있다.

## 원고와 형식화

`../../uniform/GDRC_02.tex`의 4진법 주정리와 §9의 단일 쌍 귀결을 다룬다.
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

## 유한 후보 재생성

생성 파일을 함께 저장한다. 빌드에는 Python이 필요 없다. 원하는 경우 Python 3.10 이상으로
`python masks.py`, `python reverse.py`, `python forward.py`, `python guards.py`,
`python -B lag.py`를 실행해 재생성할 수 있다. 단언문을 켜고 표준 라이브러리를 사용한다.
생성한 중간 값과 상태 집합이 필요한 모든 전이를 포함하는지는 Lean 커널이 증명한다.
