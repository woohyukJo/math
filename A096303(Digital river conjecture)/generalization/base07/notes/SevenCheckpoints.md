# Two lower estimates for the clock in base seven

Put $s=s_7$ and $F(v)=v+s(v)$. We use the same short reverse estimates as [OrderTwoReturn](../../all_bases/notes/comparison/OrderTwoReturn.md), Section 6. A displacement below a multiple $C$ will be taken positive. All clocks increase by 1.

## 1. Reverse bounds used below

For a nonnegative integer $m$ put $H=6m$. Write $A_c(B)$ for the unrestricted reverse peak with floor $B$ at coefficient $c$, as in OrderTwoReturn. We collect the bounds used here. For $m\ge5$ we may take the following ceilings $V$ on $1+A_{-1}(H-3)$.
$$
 \begin{array}{c|r}
 \text{range}& V\\\hline
 30\le H\le48&86\\
 54\le H\le98&286\\
 98<H<343&580\\
 7^p\le H<7^{p+1},\ p\ge3&9\cdot7^p+1
 \end{array} \tag{1}
$$
In the first row use $A_{-1}(49)\le85$. In the next two subtract pivots 49 and 343, respectively, and use $A_0(49)\le236$ on the excess. In the last row subtract $7^{p+1}$ and use $A_0(6(p+1))\le 2\cdot7^p$. These are exactly the pivot and reverse inequalities in that section. The floor above a pivot includes both the initial excess and all crossings into it.

In these ranges $V<7^m$ and the digit sum of any integer in $[0,V]$ is bounded respectively by
$$
 S=13,\quad 18,\quad 19,\quad 6(p+2).
$$
Whenever a positive displacement starts at most at $V$ and, while positive, obeys the upper bound
$$
 r'\le r+S-H+s(j),\qquad j=0,1,\ldots ,
$$
it becomes nonpositive within ten steps. Indeed each of the ten changes is negative and $10(H-S)-\sum_{j<10}s(j)>V$ by substitution. In the last range use $H\ge7^p$ and $7^p>60(p+2)+1+\sum_{j<10}s(j)$ for $p\ge3$. The same test works with $s(j+1)$ in place of $s(j)$, since the last sum increases by only 4.

## 2. A diagonal checkpoint at coefficient two

**Lemma.** For the exact update
$$
 x'=F(x)+2-s(i),\qquad x-i+1\equiv(-1)^i p\bmod6,\qquad p=2,4, \tag{2}
$$
a nonnegative input $x\ge i-1$ reaches $E=d7^n$, $1\le d\le6$, $n\ge2$, by clock $E$ if the starting clock is at most $E$. If the starting clock equals $E$, we assume the target has already been reached. No earlier negative output occurs.

**Proof.** Set $w=x+1$. Then
$$
 w'=F(w)+1-s(i)+6\nu_7(w),\qquad w-i\equiv(-1)^i p\bmod6 .
$$
A checkpoint $w\ge i$ is strict. Up to attainment of $E$ use the highest digit $m$ at which $w$ and $i$ differ. A units difference cannot lose the checkpoint. Otherwise let $C$ be the next multiple of $7^m$ after $i$, $i=C-u$, $w=C+z$. We have $\nu_7(C)=m$ and $C+7^m\le E$. At the first update the displacement $r=C-w$ becomes
$$
 r'=H-2-F(z)-s(u-1)-6\nu_7(w).
$$
A loss requires $r'>u-1$. For $m=1$ only $u=z=1$ can give a loss, with $r=2$ at $C$ and recovery on the next step.

While lagging before $C$, an input $r>0$ gives
$$
 r'=F(r-1)-s(u-1)-6\nu_7(w).
$$
Thus all pre-boundary ceilings for $r$ in OrderTwoReturn, Section 6, still apply. In particular the ceilings at $C$ for $m=2,3,4$ are $14,28,44$, and (1) works from $m=5$. Indeed in the latter case $r'-1$ has reverse coefficient $-1$ with first entry at most $H-3$. These estimates keep the displacements in the adjacent block. At $i=C+j$ with $0<r<7^m$ we get
$$
 r'=F(r)-H-1+s(j). \tag{3}
$$
This is bounded above by the unmodified displacement rule of OrderTwoReturn. Thus a first $r\le0$ occurs by $j=3$ in the three small orders and by $j=10$ thereafter.

For a local lag $0\le y=w-C<j$ at this return use
$$
 y'=F(y)+1-s(j)+6\nu_7(C+y).
$$
At $y=0$ the next value is $H+1-s(j)$, a checkpoint on the clocks where zero occurs. For $m=2,3,4$ only $(j,y)=(2,0),(3,1)$ need be checked, and the latter gives zero. For $m\ge5$ the following rows, including their suffixes, cover all positive $y<j\le10$ with $y-j\equiv2,4\bmod6$.

| First $j$ | $y$ and its successive values |
|---:|---|
|3|1, 0|
|4|2, 1, $-2$|
|5|3, 2, $-1$|
|6|4, 3, 6, 11|
|7|5, 10|
|8|4, 7, 12|
|8|6, 11|
|9|1, 0|
|9|5, 8, 7, 10, 9, 6, 11, 14, 19|
|10|2, 1, $-2$|
|10|6, 9, 8, 5, 4, 7, 12, 15, 14, 17, 16, 13, 18, 21, 26|

A negative local output gives $r\le2$ at $j\le12$, and (3) restores a checkpoint at the next step. Every repair occurs within the available blocks and keeps $w$ positive. Continuing at the next checkpoint proves attainment of $E$ by $w$.

If the first attainment has $w=E$ at a clock below $E$, then $x=E-1$ reaches the target on the next step by $s(i)\le s(E-1)$. A first attainment with $w=E$ at clock $E$ would require an input $x\le E-2$ at clock $E-1$. Writing $x=E-l$, the output would be $E-l+2-s(l-1)$ whenever $l\le7^n$. This is less than $E-1$ for $l\ge2$. For $l>7^n$ the maximum digit sum below $E$ gives the same strict inequality. This proves the result for $x$. $\square$

## 3. Lower speed seven

Consider
$$
 x'\ge F(x)+a-s(i). \tag{4}
$$
Allow $a\ge7$ with no phase restriction, or $a=6$ with $x-i+5\equiv(-1)^i p\bmod6$, $p=2,4$, at each step. A checkpoint here is $x\ge7i$.

**Lemma.** Starting at a checkpoint, the state reaches $7T$ by clock $T$ for $T=d7^n$, $1\le d\le6$, $n\ge3$, if the starting clock is at most $T$. Nonnegative inputs at clocks $0,\ldots,10$ also suffice. In the unrestricted case $a\ge7$, an input at clock 0, 1 or 2 suffices for $T=49$. All these assertions exclude a prior negative output.

**Proof.** At a checkpoint below the target take the highest differing digit of $x$ and $7i$. Equality with the line preserves the checkpoint when $a\ge7$ and is excluded at $a=6$. A difference in the units place alone preserves the checkpoint since the positive last digit compensates for a possible unit deficit in $a$. In the remaining cases write the differing position as $m+1$ and take $C$ to be the next multiple of $7^m$ after $i$. Thus $C+7^m\le T$. Put $i=C-u$, $x=7C+z$, $H=6m$, $r=7C-1-x$. Then
$$
 r'\le H-a-2-F(z)-s(u-1).
$$
A loss requires $r'\ge7(u-1)$, so $m\ge2$. As long as the loss continues before $C$ the displacement is nonnegative and
$$
 r'\le F(r)-a-6-s(u-1).
$$
From $C$ onwards, with $j=i-C$ and $r\ge0$ below $7^{m+1}$,
$$
 r'\le F(r)-H-a-5+s(j).
$$
For $m=2,3,4$ the respective ceilings $4,10,16$ are invariant on the left, since the digit sums there are at most 12. The first step at $C$ then restores the checkpoint since the maxima $G(4),G(10),G(16)$ of $F$ up to these values are $8,14,20$. For $m\ge5$ the estimates (1) apply on the left and permit at most ten steps on the right before $r<0$. In Section 1 use the positive displacement $r+1$ for this last statement.

It remains to get from an input $x\ge7C$ at clock $C+j$ with $0\le j\le10$ to a checkpoint. For $j=0$ this is immediate. For positive $j$, or for an initial nonnegative state at such a clock with $C=0$, the following table gives a first guaranteed checkpoint time relative to $C$. Before a checkpoint the local value $y=x-7C$ is below $7j$ at the current local clock $j$, so the prefix identities hold. To compute the entries start at the lower bound $D_j=0$. At clock $t$ use
$$
 D_{t+1}=\min_{u\ge D_t} F(u)+a-s(t)
$$
with $a=7$ for the unrestricted column. For $a=6$ restrict $u-t+5$ to the given local phase $(-1)^t p$. Stop at $D_t\ge7t$. A minimum may be checked through the first candidate value of $F$, since $F(u)\ge u$.

| Starting $j$ | $a\ge7$ | $a=6,p=2$ | $a=6,p=4$ |
|---|---:|---:|---:|
|1|9|10|3|
|2|16|10|17|
|3|22|66|59|
|4|36|66|59|
|5 through 8|71|66|59|
|9|71|108|115|
|10|120|108|115|

The lower sequences stay nonnegative. All recoveries for $m\ge5$ therefore fit before $C+7^m$. At smaller orders no such local calculation is needed after a loss. This proves the lemma by advancing checkpoints. $\square$
