# Bounded representatives for a doubly exponential interval at a chosen drift

Fix $b\ge4$, $D=b-1$, $m$ the odd part of $D$, $F(x)=x+s_b(x)$, and a nonzero doubling cycle $\mathcal R$ modulo $m$. Use $T_d(x)=F(x)+d$ and independent iteration counts. The label condition at drift $d$ means $x+d\bmod m\in\mathcal R$.

We first work with a single hypothesis about the actual river. For a positive drift $a$ and $k\ge1$ put $J(a,k)=a+Dk$. When $J(a,k)\le b^k$, use [NaturalRanks](NaturalRanks.md): $A(a,k)$ is the set of first offsets at $b^k$ under $T_a$ from the starts of this label in $[0,J(a,k))$, and $R(a,k)=|A(a,k)|$. We call this number the rank. Every first offset from below $b^k$ is smaller than $J(a,k)$ and has the label at drift $a+1$.

**Hypothesis.** For some integer $A$, put $P=b^h$, $H=Dh$. For all large $h$ suppose that when
$$
             a+Dk=P+H-A,\qquad 1\le a\le P/2 ,
$$
one has
$$
       A(a,k)\ \subseteq\ [0,C]\ \cup\ [H-C\log(2+h),H+C\log(2+h)] \tag{1}
$$
with a fixed $C$, and $|A(a,k)|$ is bounded independently of $h,a$.

[PhaseBridgeSeveral](PhaseBridgeSeveral.md) supplies this hypothesis in sufficiently large bases under the exit assumptions on the rotation sets. To verify this, the final $P^2$ positions before $b^k$ have drift $a+D(k-2h)=P-H-A$. The preceding blocks of this length have drifts smaller by $1,2,3,4$ since $k-2h$ is large. The starts are below $2P$ and every jump before the cut is at most $P+H-A$. Thus they enter block $3$ in the required range with stable phases. A record of the second kind gives a bounded offset. From $b^k-\tau P-1-w$ the next point is at distance $H-1-A-F(w)-s_b(\tau)$ above row $b^k-(\tau-1)P$. Each of the remaining $\tau-1$ steps changes the offset by $O_b(\log h)$ since at row $b^k-uP$ a nonnegative offset $y<P$ goes to $F(y)-A-s_b(u-1)$. All offsets in this short calculation are positive and below $P$ for large $h$. This gives the high interval of (1), with at most one point per early pair. The two finite lists also bound the rank.

**Theorem.** Assume (1) and its bounded rank assertion. Given **any** fixed $B>0$, there is a fixed $B'>B$ and there are arbitrarily large drifts $d\equiv2-A\bmod D$ such that every permitted start
$$
                       0\le x\le b^{\,b^{B d}}
$$
of this label at $d$ meets one of the starts $0\le v<m$ of the label. The meetings occur by the first exits at $b^{k_2}$, where $k_2=\lfloor b^{B'd}\rfloor$. Moreover $d$ can be taken from [SingleDrift](SingleDrift.md), so its simultaneous mergers in boundedly many rows hold too.

The conclusion concerns one drift on each whole interval. The same bounded representatives need not give distinct classes. No assertion is made for each prescribed drift.

## 1. Stabilizing the minimum over a range of exponents

For a positive integer $c$ take
$$
 r_c=\liminf_{a\to\infty}\ \min_{\substack{1\le k\le b^{ca}\\
                                      a+Dk\le b^k}} R(a,k).
$$
The minimum is over a nonempty finite set for large $a$. These positive integers are bounded above: in (1) choose $a$ within $D$ below $P/3$ in the required congruence. Then $k=O_b(a)$ and the rank is bounded. Since the $r_c$ are nonincreasing they take a constant value $r$ for $c\ge c_0$.

Two quantifiers are useful. There are arbitrarily large positive $w$ with an admissible $k_w\le b^{c_0 w}$ and $R(w,k_w)=r$. Also, for **every fixed** $c\ge c_0$, all admissible pairs with sufficiently large $a$ and $k\le b^{ca}$ have rank at least $r$. These statements use integrality. We do not suppose that the unrestricted minimum over all exponents is attained at a controlled height.

For such a witness $w$, choose $d$ by SingleDrift with size $\lfloor w/2\rfloor$ in the specified residue class. In particular $w/3<d<2w/3$ for large $w$. Fix an integer
$$
                   B'>\max(B+2,3c_0+3)
$$
and use $k_2$ from the statement. We establish an upper and a lower count at this same boundary.

## 2. The upper count with an enlarged input interval

Let $M=\lceil b^{b^{Bd}}\rceil+2d^2$. Use all starts of this label at $d$ below $M$, even if $M$ exceeds the natural domain length. There are at most $r$ first offsets at $b^{k_2}$.

Indeed put $k'=k_2-1$. We have
$$
 k_w+w-d-1\le k'\le\psi^{\,w-d-1}(k_w),
 \qquad \psi(t)=t+\lfloor(b^t+1)/D\rfloor .
$$
For the first inequality use $k_w\le b^{3c_0d}$. For the second, $b^{k_w}\ge w$ so $\psi(k_w)\ge w/D-1$ and $\psi^3(k_w)>b^{B'd}$ for all large $w$. Three iterations are available. By [NaturalRanks, Section 1](NaturalRanks.md),
$$
                         R(d+1,k')\le r.
$$
All our starts are below $b^{k'}$. The first exit there has offset less than $d+Dk'$, so the next block uses $T_{d+1}$ on its natural domain with the correct label. The exits at $2b^{k'}$ therefore have at most $r$ values. The rest is deterministic. This proves the upper count without enlarging the input domain of the witness itself.

## 3. Filling this count from bounded starts

Take a fixed integer $l>B'+2$ and put
$$
 h=ld,\quad H=Dld,\quad P=b^h,\qquad
 k_1=(P+H-A-d+1)/D .
$$
Here $k_1$ is integral, $k_1>k_2$ and $k_1+1\le b^{c(d-1)}$ for a fixed integer $c>\max(c_0,l+2)$. By Section 1,
$$
                         R(d-1,k_1+1)\ge r. \tag{2}
$$
All starts in this test are below $b^{k_1}$. Let $S$ be their first offsets at $b^{k_1}$. The natural domain for the shorter test at $d-1$ would be smaller by $D$. The proof of (1) from PhaseBridgeSeveral applies unchanged to these extra starts. More generally under just the stated hypothesis (1), use the **last** child of width $b^{k_1-1}$ before $b^{k_1}$. The starts lie below this child. It has drift $d-1+D$ and the same $J=P+H-A$. The preceding child sends all first offsets into its natural domain since its drift is one smaller. Consequently $S\subseteq A(d-1+D,k_1-1)$, and (1) applies.

The entire next block of length $b^{k_1}$ has local drift $d$. In particular through the first crossing of $b^{k_2}$ in that block the points of $S$ follow $T_d$. Their first offsets at $b^{k_2}$ have at least $r$ different values by (2), since any earlier identification is retained in the final exit of the longer test.

Now $S$ is in the two intervals (1) with $H=(Dl)d$. For $y\in S$ let $a=0$ or $Dl$ be the corresponding row. Take $0\le v<m$ with
$$
                         v+d\equiv 2^{-a}(y+d)\pmod m .
$$
SingleDrift merges $y$ with $v$ at its row-adjusted times, well before $b^{k_2}$. In fact the number of steps is $O(d)$ and the positions are $O_b(d^2)$ for fixed $l$. Thus the bounded starts already give at least $r$ exits. Section 2 gives at most $r$ on the whole enlarged interval, proving the theorem. $\square$

The two different exponents $k_1>k_2$ ensure that the local drift lasts long enough to compare all the required exits. The argument only uses eventual finite-rank bounds. It does not require interchanging a limit in the drift with a limit in the exponent.
