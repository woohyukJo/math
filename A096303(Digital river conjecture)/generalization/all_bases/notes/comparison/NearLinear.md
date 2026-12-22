# Near-linear return and a stronger growth dichotomy

Write $b\ge2$, $D=b-1$, $q\mid b$, $s=s_b$, $F(x)=x+s(x)$ and $\rho(i)=s(qi)$. The length in clock units is $q$ times the number of steps. Put
$$
 E_{*}(p)=(p+1)^{3/4}(\log(p+2))^{1/4}.
$$
The constants below are effective for fixed $b,q$ and any specified fixed coefficients. The two auxiliary results are the crossing lemma of [OrderedDigits](OrderedDigits.md) and the order-reversing construction of [DigitReversal](DigitReversal.md). We first track constants since the digit list will now vary with the height.

## 1. Quantitative crossing in a descending word

There are integer functions $t_p=p+O(E_{*}(p))$ and $A_p=O(E_{*}(p))$ such that the following holds. On a decreasing clock $u=b^{t_p}/q,\ldots,1$, every nonnegative trajectory with
$$
 y'\ge F(y)+A_p-\rho(u-1)
$$
reaches at least $b^p$ at some point, even from input zero. A larger additive coefficient is also allowed. No phase is needed.

Indeed for large $p$ take $r=\lceil E_{*}(p)\rceil$ and $n=r+E(r)$, $w=E(r)$ from DigitReversal. Then $\gamma=E(r)/r$ in OrderedDigits, since $D\ge1$, and
$$
 \gamma p=O\big(p\,r^{-1/3}(\log(2r))^{1/3}\big)=O(E_{*}(p)).
$$
With this **fixed** list use the crossing lemma and all its smaller induction cases. Its constant $C$ only has to dominate
$$
 D(r+3+\lceil\log_b(D+1)\rceil)+2,\qquad Dn+q.
$$
Both are $O_b(r+1)$. Thus $t_p=\lceil np/r\rceil$ and $A_p=\lceil\gamma Dp\rceil+D\lceil\log_b(p+1)\rceil+C$ have the claimed bounds. Finitely many smaller $p$ are covered by any one fixed list. The choice of a list at one height places no compatibility constraint on its choice at another height.

In particular the unrestricted reverse peak $R_a(1)$ of [FiniteExit](../common/FiniteExit.md) has
$$
 \log_b R_a(1)\ \ge\ c_b\,a^{4/3}(\log(a+2))^{-1/3}
$$
for all sufficiently large integer $a$, with a positive constant which can be chosen uniformly over $q\mid b$. Its floor-started envelope is a nonnegative path satisfying the displayed lower rule whenever $a\ge A_p$. Take $p$ to be the integer part of a sufficiently small constant times the right-hand growth rate.

## 2. Return near a power

Let $a$ be fixed. For all sufficiently large $p$ choose
$$
 N_p=\max\left\{
 p+\left\lceil\frac{A_p+a+q-1}{D}\right\rceil,\quad
 t_p+3\lceil\log_b(p+1)\rceil+C_0
 \right\}
$$
with $C_0$ a sufficiently large fixed constant. Then $N_p=p+O(E_{*}(p))$. Suppose the increasing path
$$
 x'\le F(x)+a-\rho(i)
$$
is nonnegative and below $b^p$ on its inputs and any nonnegative outputs. In the last $b^{t_p}/q$ steps before any positive multiple of $b^{N_p}$ in clock units, it cannot survive without a restart. Indeed $y=b^p-1-x$ would satisfy the lower rule of Section 1 by the complement identity of OrderedDigits, which is impossible.

An endpoint is at most its restart floor if that floor is a power of $b$ below $b^p$ or is at most $C_2 p$ for fixed $C_2$. These are the restart arguments of Section 3 of OrderedDigits. The extra $3\lceil\log_b(p+1)\rceil+C_0$ ensures both the prefix cost for a fresh start and the terminal cost for the last $Dp+|a|+3$ steps, without requiring any uniform positive lower bound on $\gamma$.

Hence a ceiling $M$ admits return in length
$$
 b^{N_p}=M\exp\big(O(E_{*}(\log_b M))\big)=M^{1+o(1)}
 \qquad\big(p=\lfloor\log_b M\rfloor+1\big). \tag{1}
$$
The return is for the stated floors. For an arbitrary floor the next power of $b$ can be used when a constant-factor increase is harmless.

## 3. Growth, lag and the signed parameters

For the remaining consequences take $b\ge3$ and use the phase assumptions and peak $K_a(H)$ of [GrowthGap](GrowthGap.md).

**Growth dichotomy.** If the bounded test at $c=a+1$ succeeds, entries of size at most $H$ at the next coefficient $a+1$ have peak $O(H)$ once their clock is at least
$$
 H\exp\big(O(E_{*}(\log_b H))\big).
$$
Indeed take the next power above the floor and a linear bound for its peak at coefficient $a$. Apply (1), then remove the nonzero clock prefix on each later block. Using this improved time for the excess over a pivot as in Section 1 of GrowthGap gives
$$
 K_a(H)\le bH+O\big((\log H)^{2+o(1)}\big). \tag{2}
$$
Here the excess entry has size $O(\log H)$ and needs only $(\log H)^{1+o(1)}$ clock units of delay. Each increment before reaching the pivot is at most $O(\log H)$.

If the bounded test never succeeds then, at every sufficiently large $H$,
$$
 \log_b K_a(H)\ge H/D-O(E_{*}(H)). \tag{3}
$$
The implied constant may also depend on the fixed test data. To check this use the short test of Section 2 of GrowthGap with time exponent $n=H/D-O(\log H)$. Choose $p=n-O(E_{*}(n))$ with $N_p\le n$, possible by Section 2 above without requiring monotonicity of $N_p$. If every short path stays below $b^p$, the return at floor $H=O(p)$ gives the successful bounded test by the same pivot proof. Otherwise the same clock translation yields a witness at coefficient $a$. In particular any strict inequality
$$
 \liminf_{H\to\infty}\frac{\log_b K_a(H)}{H}<\frac1D
$$
forces the linear alternative.

**Lag tests.** In [FiniteBounds](../common/FiniteBounds.md) a gap of $n^{2+o(1)}$ instead of a fixed higher power of $n$ suffices in the two initial lag tests. Use $J_n=n^{1+o(1)}$ from the return above with the next power of $b$ above $H_n$, then take $\Delta_n=2(B_{n+2}+1)J_{n+2}$ for that enlarged floor $B_j$. The proof is unchanged as in [OrderedDigits](OrderedDigits.md), Section 4. In particular one may use $O(n^{2+\varepsilon})$ for any fixed $\varepsilon>0$, increasing the initial depth if necessary.

**Signed reduction.** In [FiniteSigned](../common/FiniteSigned.md) and [SixIntervals](../../../base06/notes/SixIntervals.md), the allowed negative perturbation of $K$ can be taken as large as $P^\beta$ in absolute value for **any fixed $0<\beta<1$**. Here $P=b^k$ is the scale before multiplication by the prescribed leading digit. There is also a quantitative choice
$$
 -P b^{-C_3 E_{*}(k)}\le\lambda\le Dk/2 \tag{4}
$$
for sufficiently large fixed $C_3$ in FiniteSigned. In SixIntervals keep its stated upper endpoint and congruence. No positive perturbation of order $P^\beta$ is claimed.

To prove (4), write $E=E_{*}(k)$. In the two preparation words use floor
$$
 H=\lceil P b^{-B E}\rceil
$$
with $B$ a sufficiently large constant and take $C_3>B+1$. The fresh entries after resets are at most $|\lambda|+O(k)\le H$. The late-entry threshold of Section 3 is at most $H b^{C_4 E}$ for fixed $C_4$ independent of $B$ (for large $k$). Choose $B>C_4+1$ so the product of the threshold and $k$ is $o(P)$. All the gap and late-entry estimates apply. The final interval gives $|z|=O(H)$ after its first step, where $z$ is the excess over the position pivot. We still need its magnitude at the smaller copy, since this new bound can exceed the length of that copy.

Write $C$ for the fixed constant of the original signed rule and $t_*=D L_{k-1}$ for the time shift in FiniteSigned. Set
$$
 p=\lfloor k-BE/2\rfloor,\qquad L=b^{t_p}/q.
$$
By increasing $B$ once more we have $2L=o(P)$ and $L>U(Dk-1)$, since $t_p=p+O(E)$ and $p/k\to1$. Use the segment $t=t_*+L+u$, $1\le u\le L$ in decreasing order. It fits within the final interval. On the whole segment $z$ is in the smaller chart, with the constant cost raised by one since $\rho(L+u-1)=1+\rho(u-1)$.

Suppose $z$ stays negative throughout, and put $v=-1-z$. Then $0\le v<b^p$ and
$$
 v'=F(v)-Dk+2-C+\rho(u-1).
$$
Consequently $y=b^p-1-v$ satisfies
$$
 y'\ge F(y)+D(k-p)+C-2-\rho(u-1).
$$
By choice of $B$ the constant is at least $A_p$, contradicting the crossing lemma. Thus a nonnegative $z$ occurs during the segment or at its end. All subsequent fresh negative entries are $O(k)$ in magnitude. Until the desired smaller copy, their gain is at least $D(k-t_p)-O(\log k)$, positive for large $k$, since the remaining low clock indices are below $2L$. They remain $O(k)$ while negative. Positive states already satisfy the bound of FiniteSigned. We have therefore proved the required magnitude at the entry to the smaller word.

In the digit variant of SixIntervals write $t_*=m U'$ for the shift of its Section 3, with $s_6(m)=C+d$, $d$ the chosen digit, $U'=U(5k-1)$. The same proof uses $s_6(t_*+L+u-1)\le s_6(m)+1+s_6(u-1)$ by subadditivity. This gives the needed lower inequality for $y$ with the adjusted fixed constant, and equality of clock costs on the actual smaller copy. Use also $t_*=0$ for its final window. All calculations for the rest of the original proof remain valid. Since $E_{*}(k)=o(k)$, (4) includes every stated fixed $\beta<1$. $\square$
