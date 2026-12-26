# A uniform profile for the first exit of a high-cost block

Fix $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and $T_d=F+d$. Choose a stable physical label and let $\lambda$ be the limiting comparison cost for its **negative** cycle, as in [BroadRows](BroadRows.md). Set
$$
 \eta=\exp(-\sqrt{\log b}/10),\qquad 2\eta\le\rho\le1-2\eta,\qquad
 \delta=\lceil b(\lambda+\rho)\rceil .
$$
The parameter $\rho$ can place the transition anywhere in this range. Take $b$ sufficiently large and fix $0<\gamma<\sqrt{2/D}$. For sufficiently large $h$ put
$$
 P=b^h,\quad L=P/b,\quad u=\lfloor\gamma\sqrt h\rfloor,\quad
 N=P b^u,\quad d=P-Dh-1+\delta .
$$
All error estimates below are uniform in $\rho$ and the cycle. The threshold on $h$ may depend on $b,\gamma$. Fix $D\gamma^2/2<\xi<1$.

Use the ordinary path $X_i=T_d^i(X_0)$ from $0\le X_0<P$ with $X_0+d\bmod D$ on the chosen stable cycle. The first exit means the first visit at or above $NP$. While it stays in its assigned rows, write
$$
 X_i=(i+1)P-1-v_i,\qquad
 v_{i+1}=F(v_i)+1-\delta-s(i),\qquad
 v_i-i-\delta\equiv-(X_i+d)\pmod D. \tag{1}
$$

## 1. The two possible times and the profile

**Theorem.** The first exit occurs at time $N-1$ or $N$. There are three cases according to the first departure of the comparison in (1) from $[0,P)$, through time $N$.

* At a departure through $P$ the first exit has time $N$ and offset in $[0,P^\xi]$.
* At a departure below zero by time $N-1$ the first exit has time $N-1$ and offset in $[0,P^\xi]$. If the first negative output is at time $N$, the first exit has time $N$ and offset $P+O_b(h)$.
* If there is no departure the time is $N$, the offset is $P-1-v_N$, and at **every** $0\le i\le N$,
$$
 \boxed{\quad
 \left|\frac{v_i}{P}-
       \min\left(\frac{v_N}{P},\rho+\frac iN\right)\right|
       \le\eta+\frac5b .\quad} \tag{2}
$$

There are more precise statements for two parts of the entry interval.

1. If $v_0/P>\rho+\eta+5/b$, departure through $P$ is compulsory.
2. If $1/b\le v_0/P\le\rho-\eta-2/b$, there is no departure and
$$
 |v_i-v_0|\le L+P^\xi\quad(0\le i\le N). \tag{3}
$$
The exit offset is within this bound of $X_0$.
3. A negative departure requires $v_0<L$. Without departure, any increase of depth by more than $2(\eta+5/b)P$ requires $|v_0/P-\rho|\le\eta+5/b$.

In particular the exit offset divided by $P$ is close to zero on one side of the transition in entry position and close to the initial offset divided by $P$ on the other, apart from the last $1/b$ portion at the right. An orbit near the transition can have a changing depth. Formula (2) restricts its whole motion using its terminal depth, without predicting that depth.

## 2. Proof of the time assertion

On the strip the formulas (1) are immediate by complementation. A first departure overshoots either end by $O_b(h)$. Write $X_i=jP+y$ at that output, using the adjacent row, so $j=i$ at an upper departure and $j=i+1$ at a negative departure. Then $|y|=O_b(h)$. Use the signed rules of [BroadRows, Section 3](BroadRows.md) up to assigned row $N$, when $j\le N$. The cost $\delta$ is bounded above in magnitude by $2b$ and exceeds the comparison threshold by at least $\eta b$. Negative depths from these small entries stay $O_b(h^3)$. Positive entries after any switch have size $O_b(h)$ and their peak is at most $P^\xi$ by [AnyStride, (9)](../comparison/AnyStride.md). Thus the assigned rows advance by one per step.

During the last $h^4$ inputs of (1), $s(i)=D(h+u)-s(N-1-i)$, so that $v$ strictly decreases if still present. Hence an upper departure cannot be too late for the signed comparison to reach a nonnegative final offset. For precision, during the last $h^4$ signed updates every negative depth decreases by at least $Dh/2$ per step for large $h$, and a nonnegative offset stays nonnegative because $Du+\delta-1$ exceeds all the remaining $s(N-1-i)$. At a negative departure from (1) the new signed offset is already nonnegative, so even a late such departure by $N-1$ works. This proves the two times and their small offsets. If the first negative output is at $N$, its physical value directly gives the stated offset near $P$. In each case all earlier inputs are below $NP$. For an uninterrupted comparison the formula of Section 1 is exact.

## 3. Two spatial bounds

As long as (1) remains valid, after any attainment of a positive multiple $B$ of $L$ the path cannot fall below $B-P^\xi$. This is the argument of [NestedCuts, (8)](NestedCuts.md). Indeed on a fresh deficit $y=B-1-v\ge0$ the coefficient on the decreasing clock is at most $D(u+1)+\delta-1$. The first deficit is $O_b(h)$ and the logarithm of its subsequent peak is at most $(D\gamma^2/2+o(1))h$ in base $b$. This is well below $\log_b L$. It covers a first attempted negative output as well. In particular $v_0\ge L$ rules out that departure.

For $0\le r\le D$ let $t_r=rN/b$. For $t_r\le i<N$,
$$
 s(i)=r+s(i-t_r).
$$
Take a spatial multiple $B=jL$, $0\le j\le D$, with
$$
 j\le r+b(\rho-\eta).
$$
After any visit at most $B$ at or beyond $t_r$, the excess stays $O_b(h^3)$ as long as the comparison is present. A fresh entry has size $O_b(h)$. The cost on the excess is $\delta+r-j\ge b(\lambda+\eta)$ on the translated clock, with the same phase. Subadditivity gives the upper inequality, so [ShrinkingMargin](../comparison/ShrinkingMargin.md) applies. The bound precludes an upper departure when the initial visit satisfies these hypotheses.

At $r=0$ apply the two bounds at the adjacent multiples of $L$ surrounding $v_0$ in the range of (3). This proves (3).

## 4. Proof of the profile

Suppose the comparison is uninterrupted. Take $i<N$ and $r=\lfloor b i/N\rfloor$.

For a lower bound take
$$
 j=\max\left(0,\min\left(\lfloor v_N/L\rfloor-1,\quad
                            r+\lfloor b(\rho-\eta)\rfloor\right)\right).
$$
If $j>0$ then $v_N\ge(j+1)L$, so $v_i>jL$ by the upper estimate on excesses. When $j=0$ use $v_i\ge0$. Thus $v_i/P$ is at least the minimum in (2) minus $\eta+3/b$.

For the upper bound, the deficit estimate at $\lfloor v_i/L\rfloor L$ gives $v_i\le v_N+L+P^\xi$, with the zero-pivot case immediate. It remains to bound $v_i/P$ by $\rho+i/N+\eta+5/b$. Suppose this number is less than one, so $r<D$. Put
$$
 j=\lceil b(\rho+\eta)\rceil+r+2 .
$$
Then $j+1<b$. If $v_i\ge(j+1)L$, at time $t_{r+1}$ it is still at least $(j+1)L-P^\xi$. Subtract $jL$ and start the translated clock at zero. While the excess is in $[0,(b-j)L)$ the cost is exactly
$$
 \delta+r+1-j\le b(\lambda-\eta)
$$
by (1) and separation of the leading digit. The initial count is nonnegative since the excess exceeds $2b$. The lower comparison forces a hit of $(b-j)L$ within that many steps, before leaving through zero. The remaining time is at least $N/b\ge P$. This contradicts confinement. Consequently $v_i<(j+1)L$, giving the desired upper bound. The result at $N$ follows directly.

The entry consequences now follow by using (2) at zero and excluding negative departure when $v_0\ge L$. If $v_0/P<\rho-\eta-5/b$ on a surviving path, then $v_N/P<\rho$ and the minimum in (2) is constant. This completes the proof. $\square$

## 5. A consequence for a single fixed external drift

The placement of [BroadRows](BroadRows.md) works with the present $d$ and with a second drift from [DelayedRemainder](DelayedRemainder.md) covering both centers $0,P$ as in [NestedCuts, Section 2](NestedCuts.md). Every exit near either center then reaches at most one target per phase for that center. In using the zero center, the cases at times $N-1$ and $N$ carry different time corrections, as required by (1). The remaining first exits obey (2). The initial offsets in $[P,P+O_b(h)]$ from the physical placement also enter the signed chart at row one with small offset and exit near zero at time $N-1$.

The [finite tests](verify_nested_cuts.py) compare (1) with actual iteration and verify the prefix translations used here. The uniform law (2) uses the large-base comparison theorem, not an extrapolation of those examples.
