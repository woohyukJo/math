# 한 합류류를 갖는 진법

[영문 원고](papers/DigitalRiversOneAboveAPowerOfTwo.tex) · [PDF](papers/DigitalRiversOneAboveAPowerOfTwo.pdf) · [선택적 수치 점검](papers/verify.py) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25529970)

[Lean 주정리](lean/PowerFamily.lean) · [독립 명세](lean/Audit.lean) · [공리 보고서](lean/axioms.txt) · [형식화 설명](lean/HANDOFF.md)

## 정리의 범위

$b=2^\alpha+1$이고 $\alpha\ge4$라고 하자. $s_b$는 $b$진 자릿수 합이다.
임의의 고정된 정수 $d\ge0$에 대해 $T_d(x)=x+s_b(x)+d$의 모든 양의 궤도가
서로 만난다는 정리를 Lean 4.19.0 코어에서 증명했다. 두 궤도의 반복 횟수는 달라도 된다.
$d>0$이면 0에서도 출발할 수 있다.

§10에서 이 결과를 기존 2·3·5·9진법 결과와 결합하면 모든 양의 궤도가 하나의
합류류를 이루는 진법은 정확히 $b-1$이 2의 거듭제곱인 진법이라는 결론을 얻는다.
반대 방향은 $b-1$의 홀수 약수에 대해 $x+d$의 나머지를 비교하면 바로 나온다.
여러 합류류가 가능한 진법에서 나머지 조건이 충분한지는 별도 문제다.

§11은 $X$ 이하의 양의 출발점을 모두 지나는 공통점의 위치에 상계를 준다.
핵심 조건은 자릿수 합에 더하는 상수가 $d=b^h-(b-1)h-2$인 국소 모형에서,
$b^h$가 다음 $h$가 되는 무한한 척도열을 따라 제어가 된다는 것이다.

## 논증의 구조

1. $D=b-1$로 쓴다. 상태와 시계의 차이가 법 $D$에서 두 배씩 변하므로
   $\alpha$단계 후 사라진다. $b^3$ 미만에서 같은 나머지의 입력끼리만 비교하면
   $x+s_b(x)$가 감소하지 않는다. §2–4는 이 성질로 상계와 자리올림 뒤의 복귀를 증명한다.
2. §5에서는 $P=b^{D/4+6}$을 고정하고, 시계가 다음 $b$의 거듭제곱에 도달할 때마다
   $P$와 상태 사이에 필요한 간격을 회복한다. $b\ge33$은 네 구간에서
   자릿수 합을 세어 처리한다. 17진법의 48,641 대 46,835 비교는 구간 부등식으로 나온다.
3. §6의 첫 합류는 $k_0=D/4+3$에서 몫의 점화식으로 보인다. §7에서
   $k_{i+1}=(b^{k_i}-1)/D$를 두 번 적용하고, §8에서는 $k_{i+1}=b^{k_i}$를 쓴다.
   §9는 세 접두부를 이용해 실제 양의 궤도로 옮긴다.

## 검증 상태

원고 §1–9의 일반형 주정리는 `PowerFamily.statement`이다.
`FamilyAudit.allDrifts`는 자릿수 합에 대한 기초 규칙과 통상적인 반복 정의로
같은 정리를 확인한다. `FamilyAudit.gdrc`는 $d=0$에서 일반 디지털 강 추측의
양방향 명제를 다룬다. 17·33진법을 포함한 전체 증명에 외부 수치 표를 쓰지 않는다.

PowerShell에서 `lean` 하위 폴더로 이동해 `./check.ps1`을 실행하면 전체 빌드와
공리 보고 25건을 검사한다. 마지막 정리는 `propext`, `Classical.choice`, `Quot.sound`만 쓴다.
§10에서 작은 진법들을 합친 결론은 [통합 Lean 정리](../all_bases/lean/Classification.lean)
`Classification.classification`으로 증명했고, [독립 명세](../all_bases/lean/Audit.lean)로도
확인했다. §11의 정량적 상계는 논문에서만 증명한 귀결이다.
각 작은 진법의 형식화는 다음 경로에서 확인할 수 있다.

- [2진법](../../lean/Main.lean)에서는 이동항이 없는 A096303 명제를 형식화했다.
  임의의 고정된 이동항은 [통합 프로젝트의 이진법 증명](../all_bases/lean/Classification/Binary.lean)에서 다룬다.
- [3진법](../base03/lean/Audit.lean)과 [5진법](../base05/lean/Audit.lean)에서는
  고정된 이동항마다 유한한 출발 범위의 공통 도달점을 증명했다.
- [9진법](../base09/lean/Audit.lean)에서는 두 출발점의 명제와 일반 디지털 강 추측을 모두 확인했다.

`papers/`에서 `python verify.py`를 실행하면 표준 라이브러리만으로
17·33·65·129진법의 구간 하한과 첫 합류를 수치로 재점검한다.
17·33진법은 네 자리 순방향·역방향 비교도 직접 확인한다. 이 검사는 증명에 쓰이는 가정이 아니다.
PDF는 같은 폴더에서 `tectonic DigitalRiversOneAboveAPowerOfTwo.tex`로 다시 만들 수 있다.
