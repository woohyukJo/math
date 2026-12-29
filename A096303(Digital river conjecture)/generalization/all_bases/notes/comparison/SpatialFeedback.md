# Using the spatial crossings to pay for a persistent error

**Status.** A comparison lemma for the unshifted clock in [JumpSpectrum](JumpSpectrum.md). The [duration checks](verify_jump_spectrum.py) involve only rational bounds for an exponential on a compact interval.

Let $Y$ be a solution of [RotationIteration, (1)](RotationIteration.md) for a continuous nonincreasing field with $|f(z)-(1/2-z)|\le .035$, at $-3.08\le A\le-.90$. It is strictly increasing, since the lower speed is at least $.465-A-1>0$. Consider an absolutely continuous nonnegative gap $D$ on an interval beginning at $t_0$, with $D(t_0)=0$. Use one of the following indicators throughout:
$$
       I_+(t,z)=\mathbf 1_{\{\{Y(t)\}<z\}},\qquad
       I_-(t,z)=\mathbf 1_{\{1-\{Y(t)\}<z\}}.
$$
Suppose that for all $u\le t$ in the interval
$$
       D(t)-D(u)\le R(t-u)+E-\int_u^t I_\pm(v,D(v))\,dv .          \tag{1}
$$
Here $E\ge0$, $0<R<.01$. For each range take $q$ at the largest lower endpoint at most $-A$:
$$
 \begin{array}{c|rrrrrr}
  -A\text{ at least}&.90&1&1.25&1.40&1.50&1.80\\
   q&1.88&1.80&1.66&1.61&1.56&1.48
 \end{array}
$$
If $qR<.012$ then $D\le E+qR$.

## 1. Removing the fixed error

Put
$$
 z(t)=\inf_{t_0\le u\le t}
       \left(D(u)+\int_u^t[R-I_\pm(v,D(v))]\,dv\right).
$$
By (1), $D-E\le z\le D$. This is an absolutely continuous function, since after subtracting the primitive from $t_0$ it is the running minimum of an absolutely continuous function. Indeed any new decrease of that minimum on a subinterval is bounded by the variation there. Monotonicity of the indicator gives
$$
      z(t_0)=0,\qquad z'\le R-I_\pm(t,D(t))\le R-I_\pm(t,z(t)).
                                                                    \tag{2}
$$
In particular a single fixed error suffices over arbitrarily many crossings.

## 2. Time to the next integer

Write $s$ for an integer-height crossing of $Y$ and $x=\{s\}$. Enclose $-A$ in $[i/100,(i+1)/100]$, $90\le i\le307$, and $x$ in $[j/200,(j+1)/200]$, $0\le j\le199$. Use the value of $q$ at $i/100$, also at an upper endpoint if needed. Put
$$
 x_0=j/200,\quad
 V=1.547+(i+1)/100-\begin{cases}x_0&j\le196,\\0&j>196,\end{cases}
 \quad w=.465+i/100-x_0-.005 .
$$
We claim the time to the next crossing is at most $T=.99q/V$. Until the crossing, $y(t)=Y(s+t)-Y(s)$ satisfies
$$
 y'\ge w-t+y+\mathbf1_{\{t\ge1-x\}},
 \qquad y(t)\ge t+(w-1)(\exp t-1)+\exp((t+x_0-1)_+)-1 .
$$
The second inequality follows by integrating the first with factor $\exp(-t)$. It also works if the clock wraps more than once. The right side at $T$ exceeds one for each of the $218\cdot200$ cells. The check uses the first nine positive powers of the exponential series and bounds the remainder by the tenth term divided by $1-T/11$, using the upper bound for the first exponential difference when $w<1$. For the first partial interval, $\Delta Y\ge .865\,\Delta t-1/8$ follows from integrating $.465-A-\{t\}$. Hence the first crossing occurs within $1.4$ time units if the interval lasts that long.

## 3. The gain next to a crossing

Let $M=qR$ and $\tau=M/V$. We have $V>1$, $\tau<.012$ and
$$
                       (1-R)\tau\ge RT .                            \tag{3}
$$
For $I_-$ use the interval $[s-\tau,s]$. There $Y'\le V$ because the time fraction just before $s$ is at least $x-.012$ except at a seam, and $\{Y\}\le1$. Thus the distance to the next integer is at most $V(s-t)$ for $t<s$. In particular there is no other crossing inside this interval.

For $I_+$ use $[s,s+\tau]$. Here $Y'\le V-1$ until the distance above the reached integer is $.012$. Indeed for $j\le196$ the clock cannot wrap and its fraction is at least $x_0$, while for larger $j$ we used zero in $V$. The distance is at most $(V-1)(t-s)$, so $.012$ cannot be reached on this interval.

In either case, write $u$ for elapsed time from the beginning of the selected interval. The indicated distance is at most $M-(1-R)u$ throughout, by $V\tau=M$. Wherever $z$ exceeds that line, (2) gives $z'\le R-1$. Thus $z\le M$ at entry implies $z\le M-(1-R)\tau$ at exit, with the line bound also valid at intermediate times.

Before the first selected interval $z$ grows at most at rate $R$ for at most $1.4$ time units, or starts inside an interval with $z=0$ below its line. After each such interval the time to the beginning of the next one is at most the crossing-time bound $T$ at the current crossing, for either choice of side. By (3) the possible growth is covered. Partial final intervals satisfy the same upper bound $M$ by restriction, extending $Y$ to the next crossing if necessary. This proves $z\le M$ and hence the assertion. $\square$
