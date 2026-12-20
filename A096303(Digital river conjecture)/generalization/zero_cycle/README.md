# 모든 진법에서 0 주기의 합류

[수학적 논증](AlignedZero.md) · [통합 명제](../classification/lean/Classification/Basin.lean) · [독립 명세](../classification/lean/Audit.lean) · [공리 보고서](../classification/lean/axioms.txt)

$b-1=2^\alpha m$이고 $m$은 홀수라 하자. $s_b$는 $b$진 자릿수 합이고
$T_d(n)=n+s_b(n)+d$에서 $d$는 고정된 음이 아닌 정수다.
$d=0$일 때는 양의 정수에서 출발하며, $d>0$이면 0에서도 출발할 수 있다.

**모든 진법 $b\ge2$에서 $m\mid x+d$인 출발점이 정확히 하나의 합류류를 이룬다.**
따라서 이 조건을 만족하는 $x$ 하나를 고정하면, $y$가 $x$와 만날 필요충분조건은
$m\mid y+d$이다. 두 궤도의 도달 시각은 달라도 된다.

| 진법 | $d=0$에서 이 정리가 결정하는 합류류 |
|---:|---|
| 6 | 5의 배수 |
| 7 | 3의 배수 |
| 8 | 7의 배수 |
| 10 | 9의 배수 |
| 13 | 3의 배수 |

핵심은 $T_d^i(x)+d\equiv2^i(x+d)\pmod{b-1}$이다.
조건을 만족하면 $\alpha$번 뒤에는 나머지가 0이다. 이후 비교 궤도에서 자릿수 합과
시계 사이의 합동식을 매 단계 보존한다. 이 때문에 $b-1$에 홀수 인수가 있어도
0 주기 안에서는 같은 부호 점화식의 합류를 쓸 수 있다.

## 검증 상태

- 17진법 이상은 [ZeroCycle.statement](lean/ZeroCycle.lean)가 맡는다.
- 6~16진법은 [ZeroCycle.Short.statement](lean/ZeroCycle/Short.lean)가 맡는다.
- [통합 프로젝트](../classification/lean/HANDOFF.md)에서 2~5진법까지 연결했다.
  `Classification.oddClass`가 위 필요충분조건이고,
  `Classification.decimal`이 모든 양의 십진수 $x$에 대해 9의 강과 만남과
  $9\mid x$가 동치임을 증명한다.
- 두 프로젝트에서 각각 `./check.ps1`을 실행한다. Lean 4.19.0 코어만 사용하며
  공리 보고는 각각 42건과 29건이다. [순방향 검산](verify.py)과
  [역방향 검산](crosscheck.py)은 수학적 논증의 별도 확인용이다.
  형식화에서 달라진 수치와 검산 방식은 [설명서](lean/HANDOFF.md)에 있다.

이 정리만으로 십진법의 나머지 두 주기 $(3,6)$과 $(1,2,4,8,7,5)$ 안에서
합류류가 각각 하나인지 판정할 수는 없다.
