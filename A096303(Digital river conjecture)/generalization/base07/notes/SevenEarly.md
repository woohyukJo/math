# Early passage from the larger inputs in base seven

Write $s=s_7$, $F(x)=x+s(x)$, and use the exact comparison
$$
 x'=F(x)+a-s(i),\qquad x-i+a-1\equiv(-1)^i p\bmod6,\quad p=2,4. \tag{1}
$$
With $P=7^h$, $Q=P/7$, $R=P/49$ we prove the following.

**Early passage.** At coefficient 3, from clock zero and any input at least $R-6h-o(h)$, the state reaches at least $P$ by clock $2Q$ for all sufficiently large $h$. There is no negative state before the hit.

## 1. A bound for falling back below a level

Let $m\ge2$, $L=7^m$, $H=6m$. We use the unrestricted reverse peak $A_{-7}(H)$ of [SevenCheckpoints](SevenCheckpoints.md), with decreasing clock cost, coefficient $-7$ and floor $H$. There is a bound $V<L$ on this peak such that, writing $S=\max_{0\le x\le V}s(x)$,
$$
 V<2H+11-2S,\qquad S<H+5. \tag{2}
$$
Thus a deficit $r\le V$ with updates $r'\le F(r)-H-6+s(j)$ at $j=0,1$ must become negative within these two steps.

For $12\le H\le102$ in increments of six, the respective invariant ceilings are
$$
 12,18,24,30,37,53,53,54,60,66,72,79,103,103,103,103 .
$$
Check $\max_{x\le V}F(x)\le V+7$ and (2) directly. For $102<H<343$ round up to a multiple $T$ of 49. The excess over $T$ has coefficient at most $s(T)-7$, and entries at most $\max_{x<T}F(x)-T-7$. At $T=147,196$ the entries are at most 9 and 9 is invariant at coefficient $-3$. Otherwise use the bound $A_{-1}(49)\le85$ cited in SevenCheckpoints. The resulting $V=T+9$ or $T+85$ satisfies (2), using $S\le19$.

For $b=7^q\le H<7b$, $q\ge3$, round up to a multiple of $b$ when $H\ge2b$. Otherwise round up to a multiple of $b/7$, passing from $13b/7$ to $2b$ if necessary. The result $T$ satisfies $T\le3H/2$, $s(T)\le6$. The maximum of $F$ below $T$ occurs at $T-1$ by the final block of length $7^{\nu_7(T)}$, so the excess floor is at most $6q$. Use $A_{-1}(6q)\le2\cdot7^{q-1}$, by [OrderTwoReturn](../../all_bases/notes/comparison/OrderTwoReturn.md), Section 6, with its bound on $A_0(6q)$ for $q\ge4$ and $85$ for $q=3$. This gives $V\le(3/2+2/7)H$ with $S\le6q+7$, sufficient for (2).

## 2. Coefficient four

At $a=4$, from a nonnegative input at clock 0, 1 or 2, the state reaches $7T$ by clock $T+2$ for every positive multiple $T$ of 49, without prior negativity. We adapt the moving targets of [SixFast](../../base06/notes/SixFast.md).

At a target $7C$ with $49\mid C$, let $m=\nu_7(C)$ and put $r=7C-1-x$. While $0\le r<7^{m+1}$ the formulas are
$$
 r'=F(r)-10-s(u-1)\quad(i=C-u,\ 1\le u\le7^m),\qquad
 r'=F(r)-6m-9+s(j)\quad(i=C+j,\ j=0,1).
$$
Start the ordinary block with $x\ge7(C-49)$ at $i=C-47$. For $i=C-49+t$ the following lower bounds on $x-7(C-49)$ apply until $7C$ is attained.

| Local phase | $t=7,14,21,28,35,42,49$ | $50,51$ |
|---|---|---|
|2|20,67,118,165,216,263,314|331,346|
|4|24,69,116,167,214,265,312|327,344|

To check the first seven ends start with $D_2=0$ and use $D_{t+1}=\min F(z)+4-s(t)$ over $z\ge D_t$ with $z-t+3\equiv(-1)^t p_{\rm loc}\bmod6$. The minimum need only run through the first candidate value of $F$. For the final two steps use the upper rule for $r$ with $m=2$ and the same allowed residues. The clock and position prefixes add without a carry before the hit below $C$. If the starting clock is 0 or 1 in the first block and the target has already been crossed by clock 2, the initial lower bound at clock 2 still holds. These bounds keep the input in the indicated block. Earlier starting clocks reach clock 2 nonnegatively.

If the state is at least $7C$ and falls below that level before or upon reaching clock $C+2$, compare $x$ with $7i$ at the falling input. For $i<C$, the highest differing digit has position $l+1\ge m+1$. At $i=C,C+1$, a fall is impossible from $[7C,7C+343)$ by prefix addition, so the position is at least 3. In either case let $D$ be the next multiple of $7^l$ after $i$. We have $D\ge C$, $\nu_7(D)=l$, and $x=7D+z$ with $s(x)=s(D)+s(z)$ by the highest differing digit. Then
$$
 0\le7D-1-x'=6l-6-F(z)-s(D-i-1).
$$
Adopt $7D$ as target. The reverse and two post-boundary steps just proved, with (2) at $m=l$, give attainment by $D+2$. These displacement bounds are below $7^{l+1}$, so the formulas and nonnegativity are valid. On any further fall do the same. A target chosen by a fall is below $7T$ since the falling input was already at least that target and we stop on reaching $7T$. When at or above the current target at its clock plus two, advance the target clock by 49. This proves the assertion since time advances on each step.

## 3. Transfer estimates at coefficient three

Use $m=h-2\ge3$, $H=6m$, so $R=7^m$. The table lists clock $I$, position $J$, coefficient $b$ on the nonnegative excess over $J$ after $I$, and a reverse coefficient $-D$.

| $I/R$ | $J/R$ | $b$ | $D$ |
|---:|---:|---:|---:|
|3|7|1|7|
|8|14|3|9|
|11|21|1|7|
|1|7|3|9|
|4|14|1|7|

Suppose $J$ has been attained in the interval from the preceding multiple of $Q$ **strictly below** $I$ through $I$. For each fall below $J$ since that attainment use $r=J-1-x$. On the input before a fall, $x-J<Q$ since the loss is at most $H+O(1)$ and $Q=7R$. Thus $s(x)\ge s(J)$. Before $I$ an entry has $r'\le H-s(I-1-i)$ by substitution. While $0\le r<R$ the exact rules are
$$
 r'=F(r)-D-s(I-1-i),\qquad
 r'=F(r)-H-5-b+s(j)\quad(i=I+j,\ j=0,1)
$$
respectively before and after $I$. Indeed $D=3+s(J-1)-s(I-1)$ and $b=3+s(J)-s(I)$. For these pre-boundary intervals $s(i)=s(I-1)-s(I-1-i)$ since the low units of $R$ in $I-1$ suffice for the subtraction. Section 1 shows that $x\ge J$ at some clock $I+j$, $0\le j\le2$. On nonnegative excesses the rule is (1) at coefficient $b$ as long as the prefixes add without carry. Translations preserve the phase up to interchange because $7\equiv1\bmod6$.

For $b=1$ an entry at $j=0,1$ is a local diagonal checkpoint by the phase. At 2 the only exception is zero, which gives $-1$ and then a checkpoint by the negative-excess formula at $j=3$ (the same digit identity holds there). Thus [SevenHand](SevenHand.md) gives the hit of $(Q-(I\bmod Q))$ in the excess by the next multiple of $Q$ for the rows with $b=1$. We use only those rows with $I\bmod Q=3R,4R$.

We also use a bound after a hit of $J$ in the last $4R$ clocks up to and including $I$, for
$$
 (I/R,J/R)=(7,11),(14,24),(7,17).
$$
In all three cases $s(I-1)-s(J-1)=2$. A fall injects at most $H+7$ and the continuing reverse coefficient is $-1$. Indeed the available interval since the hit is at most $4R$, so we may use $s(i)=s(I-1)-s(I-1-i)$ there. For the falling input $x-J<R$ by the loss bound. By the pivot bounds of SevenCheckpoints the deficit remains below $R$ for $m\ge3$. For detail use $85$ if $H+7\le49$, then the pivot 49 and $236$ on its excess if $H+7\le98$ (using floor 49). Otherwise round up to the next power $7^p\ge H+7$ and add $A_0(6p)$ on its excess. These bounds are less than $R$ in the respective ranges. In particular the position remains at least $J-R$ at the indicated clock.

## 4. Induction

First claim that a nonnegative input at any clock $0,1,2$ at coefficient 3 reaches $P$ by $3Q$ for $h\ge4$, without prior negativity. For $h=4$ use the scalar minimum of Section 2 with coefficient 3 and residue $z-t+2$. From clock 2 the successive 49-step ends at clocks $49,98,\ldots,441$ and the first passage are

| Phase | Ends | Output at 473 |
|---|---|---:|
|2|195,386,641,778,1021,1116,1275,1682,2081|2401|
|4|223,442,681,834,1025,1118,1267,1684,2073|2405|

At a higher scale apply the claim for $Q$ to attain $Q$ by $3R$. The first row of Section 3 then gives attainment of $11R$ by $Q$. Hence at $Q$ the position is at least $10R$. Subtract $8R$ from position and $Q$ from clock. Until reaching $14R$ the local coefficient is 4. Section 2 reaches the required $6R$ by local clock $6R/7+2<R$.

At $8R$ apply the second row of Section 3. Starting by local clock 2, use the induction claim for $Q$ on the excess over $14R$, obtaining $21R$ by $11R$. The third row gives $24R$ by $14R$, so at $2Q$ the position is at least $23R$. Above $3Q$ at that clock the local coefficient is 4. Section 2 gives the remaining $4Q$ by local clock $4Q/7+2<Q$, proving the claim. If an intermediate target has already been reached at its prescribed starting clock, use that attainment. All shifts in this paragraph and the preceding one have no carry up to the respective targets. In particular the position shifts of $8R$ and $3Q$ allow the indicated $6R$ and $4Q$ increments on inputs strictly below the targets.

Finally start at least at $R-6h-o(h)$. If initially below $R$, the deficit $R-1-x$ updates by $F(r)-H-3+s(i)$ until recovery. Within two steps $x\ge R$ since the initial deficit is $H+o(H)$. The excess over $R$ has coefficient 4 up to $Q$, hence Section 2 gives attainment of $Q$ by $R$. Transfer at $R$ by the fourth row. The induction claim for $Q$ applied to the excess gives $2Q$ by $4R$. Transfer by the last row to attain $17R$ by $Q$. Thus the position at $Q$ is at least $16R$. Above $2Q$ at this clock the coefficient is 4. The remaining $5Q$ are attained by local clock $5Q/7+2<Q$, as required. $\square$
