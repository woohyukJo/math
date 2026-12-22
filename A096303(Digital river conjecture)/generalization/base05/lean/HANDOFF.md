# 5진 디지털 강 Lean 4 증명

## 결론과 실행

Lean 4.19.0 코어만 사용한다. 이 폴더에서 PowerShell로 `./check.ps1`을 실행하면
`lake build`, `lake env lean Check.lean`, `lake env lean Audit.lean`을 차례로
실행해 28개 공리 보고를 검사하고 `axioms.txt`에 저장한다. 첫 빌드는 수 분이 걸릴 수 있다.
`Quinary.lean`에서 다음을 증명한다.

- `Quinary.statement`는 모든 양의 정수에서 출발한 강이 1의 강과 만난다는 명제이다.
- `Quinary.pairwise`는 임의의 두 양수 x와 y에 대해 독립적인 반복 횟수 i와 j가 있고
  F₅ⁱ(x) = F₅ʲ(y)임을 뜻한다. 따라서 합류 동치류의 수 R(5)는 1이다.
- `Audit.lean`은 다른 자릿수 합 명세와 순방향 반복 정의로 같은 결론을 확인한다.
  `QuinaryAudit.gdrc5`는 법 4에서의 두 배 궤도 조건과 동치임을,
  `QuinaryAudit.driftCover`는 임의의 고정 상수항에서도 유한한 시작 범위마다
  하나의 공통 도달점이 존재함을 증명한다. 상수항과 시작점이 동시에 0인 경우만 제외한다.

주요 정리가 의존하는 공리는 `propext`, `Classical.choice`, `Quot.sound`이다.
삼진법에서 증명 구조를 가져왔고, 다른 프로젝트의 빌드 결과는 사용하지 않는다.
Lean 파일의 경로는 아래에서 `Quinary/` 하위를 기준으로 한다.

## 논증과 원고의 차이

원고 `../../all_bases/papers/BeyondTernaryRivers/BeyondTernaryRivers.tex`의 5진법 합류 결론을 형식화했다.
모든 진법에 대한 점근식과 4진법 부분은 이 프로젝트의 범위 밖이다.
주정리를 무효로 하는 원고 오류는 확인하지 못했다. 수치와 보조정리를 그대로 쓰지 않은 부분은 다음과 같다.

1. **척도와 기초**. `Descent.lean`에서 k₀=750, kᵣ₊₁=5^kᵣ, Lᵣ=4kᵣ−1로 둔다.
   `Initial.lean`은 처음 W(K)=5^(K/18)회에 초기 범위를 줄인다. `Base.lean`에서
   L₀=2999일 때 시각 15625의 [−1499,3266] 전부가 시각 11124에서 2490이 된다.
   이 기초를 택하면 첫 척도에서 계수 4와 8의 큰 표를 피할 수 있다.
2. **역방향 비교**. `Maximum.lean`은 하위 세 자리의 최대값과 직전 자리올림 경계를 쓴다.
   `Rev.lean`의 비교 상계는 모든 시각 i에서 x ≤ f(i+1)이면 F(x)+b ≤ f(i)+s(i)를
   만족한다. `Seeds.lean`은 바닥 3125에서 계수 0, 2, 3에 대해 3266, 6152, 31643을
   확인한다. `Coeff.lean`으로 계수를 올려 계수 8에서 5^503을 얻는다.
   `Excess.lean`과 `Sharp.lean`은 첫 준비 구간의 마지막 1/4에서 비용 한 단위를 더 이용한다.
3. **순방향 비교**. `Sets.lean`은 각 시각의 허용 상태를 술어로 표현한다.
   바닥 이하 상태의 재진입과 고정 비용별 도달 집합을 보존한다. `Period.lean`은
   바닥 80에서 길이 625인 주기와 늦은 진입 두 경우를 처리한다. `Forward.lean`은
   p≥4에서 피크 5^(3p), 6p+1 이상의 지수에서 복귀를 증명한다. p=3은 5^7 상계를 얻는다.
4. **자리올림과 끝점**. `Carry.lean`은 F가 짝수임을 활용해 경계 C부터 C+4 안에
   대각선을 회복한다. `Guard.lean`은 1≤k≤624를 묶어 계산하고 이후는 희소 접두로 처리한다.
   `Cap.lean`의 뒤처짐 귀납 기초는 깊이 5, 길이 3125이다. 음수에서 다시 들어오는 모든
   상태를 포함하되, 비음수 궤도에서는 실제 갱신식을 보존한다.
5. **부호 점화식**. `Track.lean`에서 두 구간을 같은 좌표로 옮긴다. `Early.lean`은
   시각 16 안의 재진입과 이후 90회까지의 예외를 확인한다. `Two.lean`에서 상단 탈출이
   늦음을 증명하고 `Induction.lean`에서 나머지 구간을 작은 시계에 연결한다.
   `signed`는 모든 r에서 홀수 Lᵣ과 짝수 4kᵣ₊₁의 합류를 준다.
6. **실제 궤도**. `Translate.lean`과 `Neutral.lean`은 접두를 3Q, 4Q로 옮긴 뒤
   6v_A ≤ 5A를 얻는다. `Grid.lean`, `Control.lean`, `Travel.lean`, `Active.lean`,
   `Blocks.lean`이 첫 두 구간의 실제 궤도와 행 건너뛰기 및 반복을 증명한다.
   `Rows.lean`과 `Last.lean`은 세 번째 구간에 짝수 매개변수 합류를 적용한다.
   `Embedding.lean`과 `Reduction.lean`에서 접두를 이용해 상수항을 제거한다.

## 유한 증명 재현

생성 파일도 저장소에 포함한다. 일반 빌드에는 Python이 필요하지 않다.
원한다면 같은 폴더에서 Python 3.10 이상으로 아래 순서에 상관없이 다시 생성할 수 있다.
표준 라이브러리만 사용하며 단언문이 켜져 있어야 한다.

| 명령 | 생성 파일 | 검증 내용 |
|---|---|---|
| `python masks.py` | Masks, Checks0–3, Terminal | 부호 점화식 기초의 중간 상태 집합 |
| `python reverse.py` | Reverse0–23, Words | 역방향 비교의 길이 125인 각 조각 |
| `python guards.py` | Small | 자리올림 변위의 구간별 상계 |
| `python forward.py` | Seed0–2 | 순방향 주기와 늦은 진입의 도달 집합 |
| `python -B lag.py` | Lag5 | 엄격하게 뒤처진 상태의 갱신 |

생성 스크립트는 후보를 제시한다. 각 조각의 전이와 조각 사이의 연결은 Lean이
`decide +kernel`과 일반 정리로 검증한다. `Reverse0–23`의 두 의존성 사슬은
메모리를 제한하기 위한 구성이다. 모든 조각을 한꺼번에 병렬로 빌드하면 메모리 사용량이 크게 늘어난다.
