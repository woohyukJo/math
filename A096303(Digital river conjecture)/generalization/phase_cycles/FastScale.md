# A necessary arithmetic condition for fast meetings

Let $b\ge2$, $D=b-1$, $\mu=D/2$, $s=s_b$ and $T_d(x)=x+s(x)+d$. Put $h=\lfloor\log_b d\rfloor$, $B=b^h$. Throughout, $b$ is fixed and $d\to\infty$ through positive integers. As in [ExitTimeScale](ExitTimeScale.md), consider the starts below $d$ on one label of period $l$ for doubling modulo the odd part of $D$.

**Theorem.** If the starts on this label visit a common position by time $N$, allowing different visit times, then
$$
 N\ge\left(\frac{2l}{D}-o_b(1)\right)\frac d h . \tag{1}
$$
Moreover, for any fixed $C>0$, if $N\le C d/h$ then there exist positive integers $q,a,p$ with
$$
 1\le q\ll_{b,C}1,\quad (q,b)=1,\quad p\gg_{b,C}h,\quad p\le h,
 \qquad d=\frac{a b^p}{q}-c,\qquad
 (\mu-o(1))h\le c\le(3\mu+o(1))h . \tag{2}
$$
In particular $qd$ is just **below** a multiple of a large power. Its base-$b$ digits in positions $\lceil\log_b(4qDh)\rceil$ through $p-1$ are all $D$ for large $h$. The conclusions concern the fastest scale in (1). No claim that (2) is sufficient is made.

We give the details because digit sums need not be concentrated on an arbitrary progression in a composite base. We first separate positions where short rational approximations are possible. For a long low block we then count the integer levels passed by a trajectory, even when it changes direction.

## 1. The required spread

Write $x_i=T_d^i(x)$ and $A_i(x)=x_i-x-id$. It suffices to work up to $T=\lfloor C d/h\rfloor$ for a fixed $C$, increasing $C$ if needed for (1). All errors below are uniform for $0\le x<d$ and $0\le t\le T$. We have $s(x_i)=O_b(h)$, $A_t(x)=O_{b,C}(B)$ and $x_i=O_{b,C}(B^2)$ by [ExitTimeScale, Section 1](ExitTimeScale.md).

If the common position is $Z$ and the times are $t_x\le N\le T$, the equation $Z=x+d t_x+A_{t_x}(x)$ implies $\max t_x-\min t_x=O_{b,C}(1)$. Replacing all times by the latest one $t\le N$ costs $O_{b,C}(h)$ per accumulated sum. The circle argument of [ExitTimeScale, Section 2](ExitTimeScale.md) thus gives
$$
 \operatorname{diam}_{0\le x<d} A_t(x)\ \ge\ ld-O_{b,C}(h). \tag{3}
$$
Using all starts here only enlarges the diameter.

We will repeatedly use exponential concentration for the sum of $r\le h$ independent uniform digits. For any fixed $\epsilon>0$ the probability of deviation by $\epsilon h$ from $\mu r$ is at most $2\exp(-c_{b,\epsilon}h)$. Indeed for a centered digit $V$ the exponential series gives $\mathbb E\exp(\lambda V)\le\exp(C_b\lambda^2)$ for $|\lambda|\le1$. Apply Markov's inequality to the product with a sufficiently small constant $\lambda$ of either sign.

The high prefix $\lfloor x_i/B\rfloor$ increases strictly since each step has size at least $B$. It stays below $B$ for large $h$ since $x_i=O_{b,C}(B^2/h)$ on this horizon. Thus
$$
 \sum_{i<t}\big|s(\lfloor x_i/B\rfloor)-\mu h\big|=o(B). \tag{4}
$$
In fact ordinary terms contribute at most $\epsilon ht$ and the other terms at most $O_b(h B\exp(-c_{b,\epsilon}h))$. Let $\epsilon$ tend to zero.

## 2. Selecting the power

Let $p_0=\lceil12\log_b h\rceil$. Among $p_0\le p\le h$ choose the largest index for which
$$
 |q d-a b^p|\le 2h^6,\qquad 1\le q\le h^2 \tag{5}
$$
for some integer $a$. If none exists temporarily put $p=p_0-1$.

For every $p<j\le h$ the digit at position $j-1$ has cumulative sum $\mu t+O_b(t/h^2+b^j/h^6)$ through the first $t$ inputs. To see this, take $M=b^j$ and apply the pigeonhole principle to $d/M$ with denominator limit $R=\lfloor M/h^6\rfloor$. A reduced fraction $a'/q'$ satisfies $1\le q'\le R$ and $|q'd-a'M|\le M/R\le2h^6$. By maximality $q'>h^2$. On each block of $q'$ successive inputs, the points $x_i/M$ modulo one differ from a translated grid of mesh $1/q'$ by at most
$$
 1/R+O_b(h q'/M)=O_b(h^{-5}).
$$
This follows from the bound on the individual digit sums and $M\ge h^{12}$. Counting each of the $b$ digit intervals by enlarging and shrinking it at both ends gives the stated estimate, allowing $q'$ terms for a remainder. Summing and using (4) gives
$$
 A_t(x)=\mu(2h-p)t+\sum_{i<t}s(x_i\bmod b^p)+o(B). \tag{6}
$$
Consequently (3) implies $Dp t\ge ld-o(B)$, which forces $p\gg_{b,C}h$. In particular a power in (5) exists. If $p\le h/2$ this already proves (1).

Take $a/q$ reduced in (5). If $p<h$, then $b\nmid a$ by maximality. Remove the factor $g$ of $q$ supported on primes dividing $b$, taking $g=1$ if there is none. If $g>1$, let $v=\lceil\log_2 g\rceil$ so $g\mid b^v$. Otherwise put $v=0$. Replace
$$
 (a,q,p)\quad\text{by}\quad (a b^v/g,\ q/g,\ p-v).
$$
Use the new symbols from now on. The fraction remains reduced, $(q,b)=1$, (5) still holds, and (6) is unchanged up to $o(B)$ since only $O_b(\log h)$ digits were removed. Write $P=b^p$, $c=aP/q-d$ and $u=qc$, an integer with $|u|\le2h^6$. If $h-p$ is larger than $v$, some prime $\pi\mid b$ has valuation in the new $a$ bounded by $O_b(\log h)$, because the original numerator was not divisible by $b$.

## 3. Bounding the denominator

On $q$ consecutive inputs, for $12\log_b h\le j\le p$, the ratios $x_i/b^j$ modulo one follow a translated grid of mesh $1/q$ with errors at most
$$
 (|u|+O_b(qh))/b^j=O_b(h^{-6}).
$$
Indeed the numerator of the step $a b^{p-j}/q$ is prime to $q$. On that block the mean digit at position $j-1$ differs from $\mu$ by $O_b(1/q+h^{-6})$. Counting the other low positions trivially, and allowing an incomplete group, gives by (6)
$$
 A_t(x)=Dh t+O_b(ht/q+t\log h+qh)+o(B).
$$
This is incompatible with (3) if $q$ is unbounded along a subsequence. Hence $q\ll_{b,C}1$ for the rest of the proof.

## 4. Motion relative to a rational step

Group $q$ successive updates, and put
$$
 Z_j=x_{jq}-j aP=x+A_{jq}(x)-ju,\qquad
 Z_{j+1}-Z_j=\sum_{i=0}^{q-1}s(x_{jq+i})-u . \tag{7}
$$
Here $Z_j$ can be negative. All steps have size $O_{b,C}(h^6)$ and all positions have magnitude $O_{b,C}(Bh^6)$. For $0\le i<q$ the low $p$ digits at input $jq+i$ are those of
$$
 Z_j+i d+v_i\bmod P,\qquad 0\le v_i\le C_{b,C}h ,
$$
since $q$ is bounded.

For a fixed $\epsilon>0$ call an integer $z$ bad if for some such $i$ and some integer $v$ in this range the digit sum of $(z+i d+v)\bmod P$ differs from $\mu p$ by more than $\epsilon h$. Concentration and the union bound show that in each full period there are at most $O_{b,C}(hP\exp(-c_{b,\epsilon} h))$ bad integers. In the range of (7), even the union of their $O_{b,C}(h^6)$ neighborhoods has total length $o(B)$, because $P\le B$ and all losses apart from $B$ are polynomial in $h$. Denote this union by $E_\epsilon$, taking the radius large enough to cover every step starting at a bad integer.

We first prove the band for $c$ in (2). Suppose that for some fixed $\delta>0$ we have $c<(\mu-\delta)h$ or $c>(3\mu+\delta)h$. By (4), using $0\le s(x_i\bmod B)\le Dh$, there is a common sign $\sigma$ (respectively $+1$ or $-1$) such that
$$
 \sigma(Z_{j+1}-Z_j)\ge q\delta h-e_j,\qquad
 e_j\ge0,\quad \sum_j e_j=o(B)
$$
through all full groups up to time $t$. Thus the total length moving against this sign is $o(B)$. In the chosen direction the length traversed **inside** $E_\epsilon$ is also $o(B)$. Indeed the forward length there minus the backward length there has absolute value at most $|E_\epsilon|$, by telescoping the integral of its indicator along the successive steps.

It follows that the number of bad input groups is $o(B/h)$ by summing the displayed inequality over just those groups. Hence in (6) the low sum differs from $\mu p t$ by at most $\epsilon ht+o(B)$, including the final incomplete group. Arbitrarily small $\epsilon$ now contradicts (3), proving the band.

## 5. The upper digits when $p\ge h/2$

It remains to prove (1) when the new $p$ exceeds $h/2$. We claim an absolute-deviation version of the upper-digit estimate:
$$
 \sum_{i<t}|s(\lfloor x_i/P\rfloor)-\mu(2h-p)|=o(B). \tag{8}
$$
In view of (4) it suffices to handle the $h-p$ digits immediately above the cut $P$.

Put $r=h-p-\lceil20\log_b h\rceil$. If $r\le0$ the discarded digits have total cost $O(t\log h)=o(B)$. Otherwise let $L=b^r$. We have $L\le P/h^{20}$ and $L\le b^{h/2}$. Along any residue class of indices modulo $q$, take successive blocks of $L$ terms. On each such block, starting at time $i$, the integers
$$
 \lfloor x_{i+jq}/P\rfloor,\quad 0\le j<L,
$$
differ from $\lfloor x_i/P\rfloor+ja$ by at most one, by (7) since $O_{b,C}(L h^6)<P$. Incomplete blocks cost $O_b(q Lh)=o(B)$.

Here is a concentration estimate modulo $L$ valid even if $a$ shares primes with $b$. For any integer $z$ let $U=(z+ja)\bmod L$ with $j$ uniform in $[0,L)$. For $1\le k\le r$ put $G_k=\gcd(a,b^k)$, $G_0=1$. By the prime $\pi$ from Section 2 we have, for $0\le i<k$,
$$
 \frac{G_k}{G_i b^{k-i}}\le \min(1,h^{O_b(1)}2^{-(k-i)}).
$$
Indeed the contribution at $\pi$ to $G_k/G_i$ is at most $\pi^{O_b(\log h)}$, whereas its contribution to $b^{k-i}$ is at least $2^{k-i}$. The other prime factors give ratios at most one.

Conditional on any possible value of $U\bmod b^i$, the index $j$ is uniform in a class modulo $b^i/G_i$ within $[0,L)$. Thus $U\bmod b^k$ is uniform on a translated grid of spacing $G_k b^i/G_i$. This follows since $\gcd(a b^i/G_i,b^k)=G_k b^i/G_i$, prime by prime. The conditional expectation of digit $k-1$ differs from $\mu$ by at most $O_b(G_k/(G_i b^{k-i}))$, by counting the $b$ equal subintervals of the grid. Consequently the expected product of the centered digits at $i-1$ and $k-1$ satisfies the same absolute bound for $1\le i<k$. Summing the diagonal terms and these bounds gives
$$
 \mathbb E(s(U)-\mu r)^2=O_b(r\log(2h)).
$$
This applies to all three fixed translates $z-1,z,z+1$. Even when the correction by at most one varies with $j$, the mean absolute deviation is bounded by the sum of the three mean absolute deviations, hence $O_b(\sqrt{h\log(2h)})=o(h)$. Restoring the omitted $O_b(\log h)$ digits proves (8).

## 6. Bounding net motion

We now have $|c|=O_b(h)$. For each full group starting outside the bad set of Section 4, (7) and (8) give
$$
 |Z_{j+1}-Z_j-q(Dh-c)|\le q\epsilon h+e'_j,\qquad
 e'_j\ge0,\quad \sum_j e'_j=o(B).
$$
Every step starting at a bad integer lies entirely in $E_\epsilon$. In bounding net forward motion, the total signed contribution **inside** $E_\epsilon$ is at most $|E_\epsilon|$, even if the trajectory repeatedly returns there. Outside $E_\epsilon$ retain only positive contributions, each at most $q(Dh-c)_++q\epsilon h+e'_j$, where $v_+=\max(v,0)$. Apply the same argument to backward motion. The incomplete last group costs $O_b(qh)$. By (7) we conclude
$$
 \min(c,Dh)t-\epsilon ht-o(B)\le A_t(x)
 \le \max(c,Dh)t+\epsilon ht+o(B).
$$
The error $o(B)$ here can depend on $\epsilon$. The spread over all starts is at most $|Dh-c|t+2\epsilon ht+o(B)$. By (2) its first term is at most $(\mu+o(1))ht$. Now (3), $t\le N$ and then $\epsilon\downarrow0$ give (1).

In fact on this branch $|D-c/h|\ge l/C-o(1)$ is necessary if $N\le Cd/h$. Very close tuning to $c=Dh$ cannot yield a full merger on this time scale when $p>h/2$. $\square$

All these arguments are lower bounds on the time required, including for common visits at a first exit. They do not preclude longer mergers or show that the arithmetic condition (2) is sufficient.
