# 4진법의 두 합류류

[영문 원고](papers/BaseFour.tex) · [PDF](papers/BaseFour.pdf) · [유한 검사](papers/verify.py) · [독립 검산](papers/crosscheck.py)

같은 원고는 6·7·8진법과 함께 [일반화 원고 04](../all_bases/papers/DigitalRiversInBasesFourSixSevenEight/DigitalRiversInBasesFourSixSevenEight.tex)의 8절에도 들어 있다.

## 결론과 검증 범위

4진 자릿수 합을 $s_4$로 쓰고 $F(n)=n+s_4(n)$라 하자.
양의 정수 두 개의 궤도가 만날 필요충분조건은 **두 수가 모두 3의 배수이거나,
모두 3의 배수가 아닌 것**이다. 같은 의미로, 모든 양의 정수의
궤도는 1과 3의 궤도 중 정확히 하나와 만난다.

원고는 더 일반적으로 고정된 정수 $\lambda\ge0$와
$T_\lambda(n)=F(n)+\lambda$를 다룬다. 이때는 $x+\lambda$와 $y+\lambda$를
3으로 나누어 같은 기준을 적용한다. $\lambda>0$이면 0에서도 출발할 수 있다.

[Lean 프로젝트](lean/HANDOFF.md)에서 4.19.0 코어로 이 명제를 증명했다.
[Quaternary.driftStatement](lean/Quaternary/Stride/Drift.lean)가 임의의 고정된 이동항에서의
필요충분조건, `Quaternary.exactClasses`가 합류류가 정확히 두 개라는 명제이다.
[독립 명세](lean/Audit.lean)도 같은 결론을 준다. `lean`에서 `./check.ps1`을 실행하면
빌드와 공리 보고 55건을 검사한다. 최종 정리의 공리는 `propext`, `Classical.choice`, `Quot.sound`
세 가지다. [공리 보고서](lean/axioms.txt)와 [손증명과의 차이](lean/HANDOFF.md)를 참조하면 된다.

## 왜 한 번 더 진행하는가

$F(n)\equiv2n\pmod3$이므로 나머지가 1과 2인 두 출발점은 같은 횟수만큼
진행해서는 만날 수 없다. [일반화 연구 02](../all_bases/papers/BeyondTernaryRivers/BeyondTernaryRivers.tex) §7–9에서 첫 세 대표를 얻고,
새 원고 §8의 접두부를 택하면 두 대표가 나머지 1과 2인 상태로 다음 구간에 들어간다.

그곳에서 행의 너비를 $B=2\cdot4^k$로 두면 $s_4(2i)$가 시계의 자릿수 합이 된다.
나머지 1 쪽은 한 행을 두 번 거치고, 나머지 2 쪽은 매번 다음 행으로 진행한다.
이제 두 경로는 같은 행에서 같은 나머지를 가지므로, 부호 점화식으로 한 점에 모을 수 있다.
원고의 식 (22)는 실제 두 대표의 반복 횟수가 정확히 하나 차이 나는 합류점을 준다.

국소적인 예로 $T_{498}$에서는 $1$을 513번, $2$를 512번 진행하면 모두 262151에 도달한다.
이 예는 횟수 차이를 보여 준다. 전체 증명은 무한히 증가하는 별도의 척도열을 사용한다.

## 재현

이 폴더에서 Python 3.10 이상으로 다음을 실행한다. 두 프로그램 모두 표준 라이브러리만 쓴다.
검사식이 실행되도록 `-O` 옵션은 사용하지 않는다.

```powershell
python papers/verify.py
python papers/crosscheck.py
```

| 검증 항목 | 첫 검증기 | 독립 검증기 |
|---|---|---|
| 역방향 상계 | 누적 최댓값의 전파 | 허용 출력에서 안전한 입력 구간을 역산 |
| 순방향 상계와 복귀 | 매 시각 재시작과 도달 상태 추적 | 상한 초과 또는 미복귀의 역상을 추적 |
| 자리올림 뒤의 복귀 | 작을 때 162회 손실, 그 뒤 61개 구간 | 경계 상대좌표와 89개 구간으로 재분할 |
| 부호 점화식 기초 | 법 3 조건을 만족하는 498개 입력의 이미지 집합 | 모든 입력에서 독립적으로 반복 |

시각 16384의 허용 입력은 시각 10354에 모두 735가 된다. 두 파일이 담당하는 범위는
[원고](papers/BaseFour.tex)에서 명시한 수치 부등식과 기초 사례다.
앞 구간의 비교 정리는 [연구 02](../all_bases/papers/BeyondTernaryRivers/BeyondTernaryRivers.tex)의 4진법 결과를 사용한다.
