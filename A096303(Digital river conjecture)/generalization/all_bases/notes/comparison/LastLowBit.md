# Excluding a fast hit at a selected low bit

Let $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and use the full stable nonzero cycle modulo $D$, with representatives $d_{i+1}=2d_i-D\epsilon_i$ and $\epsilon_i\in\{0,1\}$. Write
$$
                    r_+=\min_{\epsilon_i=1}d_i .
$$
Fix an absolute $\delta>0$. We take $\ell\ge\delta b$ for the period and $b$ sufficiently large in terms of $\delta$. This hypothesis on $\ell$ holds in the remaining range of [PersistentFastLoss](../rivers/PersistentFastLoss.md).

Use the ordinary comparison
$$
          x_{i+1}=F(x_i)+A-s(i),\qquad x_i-i+A-1\equiv d_i\bmod D .
$$
At a deadline $S=b^n$ take $d_S$ as tag, extending forward by doubling from any first hit of $bS$ before $S$. We permit entry at an arbitrary clock in $[0,S]$ at a nonnegative height $\le n^{12}$.

**Theorem (hand proof candidate).** For each such cycle there is a positive fraction of all its tags, bounded below in terms of $\delta$, for which there can be **no first hit by $S$** at any coefficient in
$$
                       0.49b\le A\le \min(0.56b,r_+) .            \tag{1}
$$
The same tags work for all sufficiently large $n$. The test of the tag uses the full cycle, without any separate distribution assumption on shorter rotation orbits.

The analytic estimate is the classical Burgess bound for short character sums. Its role is to control how many times the count of [TwoStates](TwoStates.md) can increase before an ordinary carry in the final part of the clock. We give the estimates including this part of the argument.

## 1. Visits near an endpoint

Let $q$ be the reduced denominator of $d_0/D$. Thus $q$ is odd, $q\mid D$ and $\ell=\operatorname{ord}_q(2)$. After division by $D/q$ the representatives form a coset of $\langle2\rangle$ in the units modulo $q$, of index at most $1/\delta$.

For an interval $I$ of at most $\ell$ consecutive indices and an interval $J$ of $M$ consecutive residues inside $[0,D)$,
$$
  \#\{i\in I:d_i\in J\}
     \le \frac{|I|M}{\ell}
                 +O_{\delta,\varepsilon}\big(M^{1/2}b^{3/16+\varepsilon}\big).
                                                                    \tag{2}
$$
Indeed expand the time interval on the cyclic group of order $\ell$. The normalized Fourier coefficients have total absolute value $O(\log(2\ell))$ by the finite geometric series, and the constant term contributes at most $|I|M/\ell$. Each nontrivial frequency is a character of $\langle2\rangle$. Extend it to the unit group modulo $q$ and multiply by the coset indicator. The extension exists by adjoining one generator at a time, taking the appropriate root of its first power in the subgroup. Expanding the indicator averages over the characters trivial on $\langle2\rangle$, with unit factors. Each resulting character is nonprincipal by restriction. The interval of reduced representatives has length at most $M$.

We use the $r=2$ case of the [Burgess estimate](https://doi.org/10.1112/plms/s3-13.1.524), also recalled for general moduli following [Heath-Brown and Pierce, (1.2)](https://arxiv.org/pdf/1404.1677#page=1). For a primitive nonprincipal character of conductor $q_0$ the bound over $H$ consecutive integers is $O_\varepsilon(H^{1/2}q_0^{3/16+\varepsilon})$. To pass to modulus $q$ impose coprimality at the additional primes by inclusion and exclusion. Terms with divisors coprime to the conductor are shorter interval sums with constant character multipliers. The divisor bound $b^{o(1)}$ and the logarithm above can be absorbed by choosing a smaller positive $\varepsilon$ first. This gives (2). In particular for $M$ comparable to $b^{2/5}$, with any fixed factors, the error is $o(M)$.

## 2. An upper bound for the count down to the last ordinary carry

Suppose a hit by the deadline exists. Project it as in [FiniteSpeedB, Sections 1–2](FiniteSpeedB.md), with a fixed sufficiently large $Z$. The upper projection applies for (1): as explained in [TwoStates, Section 3](TwoStates.md) it only needs the upper margins on $A$, the bound $2-U-A/b\ge Z^{-2}$ and the negative ceiling on the excess after removing two high clock digits. Here $U\le1$ and $A+1-2D<-\lceil D/2\rceil-3$. Make the last projection from height $n_0+1$ to $n_0$ in that proof, keeping the same hit data and deadline tag. The entry after projection is at most $D(n_0+2)+A$: the ceiling on the excess in this last projection is invariant since at this fixed height the digit sum below it is at most $D+n_0+3$. This applies to a fresh crossing too. We now use $S=b^{n_0}$, where $n_0$ is an absolute constant. The projected portion is present by $S-4b$, since an input below $bS$ has one-step gain $O_{n_0}(b)$.

Set
$$
     x_i=bi+b-A+d_i+D m_i,\qquad
       k_i=\left\lfloor\frac{b-A+d_i-m_i}{b}\right\rfloor,\qquad
       q_i=\lfloor x_i/b\rfloor=i+m_i+k_i .
$$
Until the first hit use the exact identity [TwoStates, (5)](TwoStates.md)
$$
     m_{i+1}=m_i+\epsilon_i-k_i-
          \sum_{j\ge1}\left(
           \left\lfloor\frac{q_i}{b^j}\right\rfloor
                          -\left\lfloor\frac{i}{b^j}\right\rfloor\right).
                                                                    \tag{3}
$$
The entry count is bounded above by an absolute constant. If $m_i<0$, then $k_i\ge\epsilon_i$ by (1), and $m_{i+1}\le m_i+|m_i|/D+n_0+1$ by the floor differences. If $0\le m_i\le b^{0.45}$, then $k_i=0,1$ and the sum is nonnegative. The count can increase by at most one, and an increase requires
$$
                       r_+\le d_i<A+m_i .                           \tag{4}
$$

We claim that $m_i\le C_\delta b^{2/5}$ through the hit, independently of its clock. Let $V=\lceil b^{2/5}\rceil$. On any interval of length at most $\eta b$ with $\eta=\delta/20$, from an upper bound $H$ a fixed multiple of $V$ the count remains below $2H$. Before a first violation, positive increases from nonnegative counts need (4) in the interval of length at most $2H$ above $r_+$. By (2) there are at most $H/10+o(H)$ such increases. A step from a negative count resets the upper bound to at most $n_0+1$. Thus by iteration through a bounded number of these intervals, from $m\le V$ we have $m\le C_0V$ for the next at most $b$ steps. Here $C_0$ depends only on $\delta$, and $2C_0V<b^{0.45}$ for sufficiently large bases.

For completeness this bound can be restarted at each multiple of $b$. Consider the inputs up to the one before a multiple $B\le S$. Use the last $\lceil C_0 V\rceil$ inputs, or the part present after entry if shorter, and the bound $m_i\le C_0 V$. Write $v=B-i$. For $m_i\ge v$ at least one is subtracted in the sum of (3). For $0\le m_i<v$ use $m_i\le v-1$. Hence the positive part of $m_i-v$ increases by at most the indicator of (4), or is reset to at most $n_0+1$ from a negative count. It is initially zero or bounded by the initial count allowance. By (2) the number of possible (4) in this short interval is
$$
                O_\delta(V^2/b)+o(V)=o(V).
$$
Thus $m_B\le V$ at every multiple reached. Start with the partial period after the original entry and iterate on whole periods, then a final partial one if needed. This proves the claim.

## 3. Two phases separated by $b+1$ steps

There is a positive proportion, bounded below in terms of $\delta$, of tags with
$$
                       d_{S-b-1}>3D/4,\qquad d_S<0.48D .            \tag{5}
$$
The conditions use only the relative indices and therefore specify tags independently of $S$.

Here is a proof that allows correlations at the two indices. Work along any sequence of the indicated bases and pass to weak limits of the empirical measures of
$$
               (x,y)=(d_i/D,d_{i+b+1}/D)
                            \quad\text{on }\mathbb T^2 .
$$
They are invariant under simultaneous doubling, and dominated by $1/\delta$ times the measures from the full lists $(t/q,2^{b+1}t/q)$ for $0\le t<q$. After subselection the latter converge to Haar measure on a closed subgroup, with both marginals uniform. Indeed each Fourier coefficient equals zero or one according as $a+2^{b+1}c$ is nonzero or zero modulo $q$ at frequency $(a,c)$. Stabilize these tests on a subsequence. Their persistent relations form a subgroup of $\mathbb Z^2$ of rank at most one since $q\to\infty$ and both multipliers are units. In rank zero the limit is uniform on the torus. Otherwise a generator gives a finite union of circles
$$
                     v y-p x=t_0\bmod 1,\qquad (p,v)=1,\quad v>0,
                         \quad p\ne0
$$
with parallel directions and finitely many rational values of $t_0$. The Fourier assertion follows also by integrating directly on these circles.

The limiting cycle measure in the first case must be uniform, and in the second it is uniform on each circle to which it gives positive mass, with possibly different weights. Indeed it has a bounded density relative to the dominating Haar measure. Its Fourier coefficient at a given frequency equals the coefficients at all doubled frequencies. Unless the frequency is constant on each circle, these tend to zero by the Riemann–Lebesgue lemma in the circle parameter, and likewise in the full torus case for every nonzero frequency. This proves the assertion. The weights on the circles are invariant under $t_0\mapsto 2t_0$, so every positive-weight circle belongs to a periodic orbit of this finite map.

If (5) had vanishing proportion, the open rectangle
$$
                           (3/4,1)\times(0,0.48)
$$
would be avoided by every positive-weight circle. For $v\ge3$ the $v$ equally spaced values at any $x$ already give an intersection. For $v=2$ avoidance requires one of the two values to stay in $[0.48,0.5]$ modulo $1/2$, although it moves a distance $|p|/8$ as $x$ varies. This is impossible. For $v=1$, write $y=px+t_0$. If $|p|\ge3$, the image of the $x$ interval has length at least $3/4$ before reduction. The remaining possibilities require
$$
 \begin{array}{c|cccc}
 p & 1&2&-1&-2\\ \hline
 \text{allowed }t_0 & [0.73,1] & [0.98,1]& [0.48,0.75]&[0.48,0.50].
 \end{array}
$$
Take $1=0$ on the circle. For the first two intervals a doubling orbit confined to the interval is zero, by doubling the distance to one. For the fourth interval there is no such orbit. For $[0.48,0.75]$ an element below $1/2$ doubles out of the interval, so an entire orbit would have to stay in $[1/2,0.75]$, again impossible. Thus the limit would be on $y=x$ or $y=2x$.

On either graph the limiting Fourier coefficient of $y-px$ is one, so
$$
                             q\mid 2^{b+1}-p
$$
eventually along the subsequence. To justify this last step, if the quotient $q/\gcd(q,2^{b+1}-p)$ tends to infinity the full lists for this difference tend to the uniform law, which cannot dominate a point mass. If along a subsequence it stays bounded and is always at least two, the cycle representatives divided by $D/q$ are units modulo $q$, so the difference is a nonzero fraction with bounded denominator. This also excludes a point mass at zero.

For $p=2$ this would give $\ell\mid b$. Since $\ell\mid\varphi(D)$, put $v_0=b/\ell$, $w_0=\varphi(D)/\ell$. These are bounded positive integers and $\gcd(D,\ell)=1$. For $p=1$ use $v_0=(b+1)/\ell$, $w_0=\varphi(D)/\ell$ and $\gcd(D,\ell)\le2$.

For both cases one can use [PhaseRectangles, Section 4](../rivers/PhaseRectangles.md). Here are details. Write $b+1$ or $b$ as $D+c_0$ with $c_0=2$ or $1$, respectively. Then
$$
                \varphi(D)/D=(w_0/v_0)(1+c_0/D).
$$
If $D$ has $t$ distinct prime factors, $2^{t-2}\le w_0$, since $\ell$ divides the least common multiple of the totients of the odd prime powers in $D$. Write $P_i$ for the product of its first $i$ primes in increasing order, $P_0=1$. For $i<t$ the corresponding partial Euler product exceeds $w_0/v_0$ by at least $1/(v_0P_i)$, and by at most $(t+2)/p_{i+1}$. Hence $P_{i+1}\le v_0(t+2)P_i^2$ and $P_t$ is bounded. But $D/P_t\mid\varphi(D)$ and $\gcd(D,\ell)\le2$, so $D/P_t\le2w_0$. This contradicts $D\to\infty$ and proves (5).

## 4. Two ordinary carries

Write $B_0=S-2b$ and $B=S-b$. Exclude tags with (4) even potentially possible in the last $\lceil 2 C_0 V\rceil$ clocks before $B_0$, using the interval $[r_+,r_++\lceil 2 C_0 V\rceil)$ for the digit. This removes only $O_\delta(V^2)=o(\ell)$ tags: the map from tag to digit at any one of these clocks is a permutation. Keep a tag satisfying (5) among those remaining.

On this final approach to $B_0$, a nonnegative count cannot increase by (3), and decreases by at least one when $m_i\ge B_0-i$. A nonpositive count cannot become positive here. Indeed for $|m_i|\le b/3$ below zero, the quotient is at most $i$ and lies in the same $b$-block for these clocks, so the sum vanishes. A more negative count stays negative by the bound of Section 2. Thus $m_{B_0}\le0$ if reached. The uniform count bound also precludes an earlier hit, since a hit at or before $B_0$ would require count at least $b$.

On $[B_0,S)$ a nonpositive count stays nonpositive. For $m_i=0$ this follows from $k_i\ge\epsilon_i$, $q_i\ge i$. For $-b/3\le m_i<0$ the potential borrow in (3) is at most one, since the only boundaries crossed backwards are ordinary multiples of $b$ (not of $b^2$). Deeper negative counts remain negative. Thus a hit before $S-1$ is impossible. By (5) both bits at $B-1,B$ equal one. At $B-1$ a zero count drops to $-1$, and a negative count stays negative since there is no borrow nearby. At $B$, count $-1$ has $k_B=1$ and $q_B=B$, so it stays negative. Smaller counts also stay negative. For $B<i<S$, a count of $-1$ again has no borrow, and all smaller counts stay negative using the bound of one. Consequently $m_{S-1}\le-1$ and there is no hit there. Also $m_S\le-1$, and
$$
               x(S)-bS\le b-A+d_S-D=1-A+d_S<0
$$
by (5). This contradicts the proposed hit. All exclusions were uniform in (1), proving the theorem. $\square$

[The integer checks](verify_fast_barrier.py) compare the floor formula, the two-carry test and the phase computation. They do not test the limiting character estimate. The application to labels is in [AdjacentDigits](../rivers/AdjacentDigits.md).
