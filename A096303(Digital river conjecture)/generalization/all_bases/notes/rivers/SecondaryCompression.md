# A second compression inside a signed row

Let $b\ge2$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. Fix an integer $a$ and $C>0$. For large $h$ take
$$
 P=b^h,\qquad d=P-Dh-a,\qquad Q=P^2,\qquad T_d(X)=F(X)+d .
$$
A signed row is $X=iP+y$ with $-P\le y<P$. The next tentative offset uses row $i+1$. We work just before row $P$, with the two exact rules
$$
 \begin{aligned}
 y'&=F(y)+s(i)-Dh-a &&(y\ge0),\\
 y'&=y+s(i-1)-s(-1-y)-a &&(y<0).
 \end{aligned} \tag{1}
$$

**Theorem.** For some fixed integers $c_0,L\ge1$ and $p\ge1$, a fixed real $R>1$, and all large $h$, put
$$
 k=\lfloor\log_b(h/R)\rfloor,\quad T=b^k,\quad I=P-LT .
$$
From every position $(I-c_0)P+y$ with $|y|\le Ch$, advance by $c_0+2T$ ordinary updates. There are no repeated or skipped rows during these updates, and the number of distinct resulting positions is
$$
 O_{b,a,C}\big((1+\log h)^p\big). \tag{2}
$$
All these positions are still below $Q$. The same bound holds for starts that visit the indicated interval at different times if we count their meeting classes. One may also end at any later common row before an outer block transition, provided the signed descriptions remain valid up to that row. The proof of the count only follows the trajectories through the indicated $c_0+2T$ steps.

The reduction uses no hypothesis on the critical coefficient, exit or lag. In particular $h$ need not be close to a power of $b$. This is a statement about inputs already near a row boundary. It does not show that every older orbit reaches the specified interval.

## 1. A large fixed coefficient and two words

We will use a constant $A_0$ such that at every coefficient $c\ge A_0$ the lower comparison from any nonnegative height at clock zero
$$
 z'\ge F(z)+c-s(t),\qquad t'=t+1
$$
stays nonnegative and satisfies $z_t\ge t-O_b(1+\log(2+t))$. This is [FastStride](../comparison/FastStride.md) with stride one. We also take $A_0\ge27D$.

Choose a large fixed integer $g$ and set $R=b^g$. Let $f$ be a fixed positive integer, independent of $g$, such that $b^f>100 b(C+D+10)$. Set
$$
 W=b^{g+f}T,\quad
 A=2D(g+f)+A_0+|a|+10 ,
$$
rounding $A_0$ up to an integer. Then $W>100(C+D+10)h$ and $W=O_{b,C}(h)$ since $RT\le h<bRT$. Choose a fixed $L\ge4$ with $s(L-1)=A-a$ and with units digit of $L-1$ equal to 1, for example by using ones. Thus $s(L-2)=A-a-1$.

In the two consecutive words
$$
 i=I+\epsilon T+t,\qquad \epsilon=0,1,\qquad 0\le t<T,
$$
we have $s(i)=Dh-Dk-s(L-1-\epsilon)+s(t)$. For $y\ge0$ this gives the exact update
$$
 y'=F(y)-Dk-A_\epsilon+s(t),\qquad A_\epsilon=A-\epsilon . \tag{3}
$$
Throughout these words and the preceding fixed number $c_0$ of steps, both $s(i)$ and $s(i-1)$ are $Dh-O(k+1)$ by complementation. Any negative offset of magnitude $O(h)$ gains $Dh-O(k+1)$ on one update, while a step on the nonnegative side changes the offset by $O(k+1)$ at height $O(h)$. Choose $c_0>2C/D+5$. At $I$ the offset is at most $(C+D+2)h$ and if negative it has magnitude $O(k+1)$. Such a fresh negative offset, there or elsewhere in the two words, has next value
$$
 y'=Dh+O(k+1). \tag{4}
$$

## 2. There is no second return to zero after (4)

All nonnegative runs remain below $W/2$. Indeed (3) can also be written $y'=F(y)-A_\epsilon-s(T-1-t)$. By [ExplicitCeilings, Section 1](ExplicitCeilings.md) the peak from a fixed input bound is at most $3b$ times that bound in a single word. To avoid doubling this factor when a run crosses the join, one can use [AnyStride, (2)](../comparison/AnyStride.md) in each of the two words. For a fixed coefficient this increases a floor of order $h$ by $o(h)$, so the stated bound follows from the initial estimate and (4). All sign changes are therefore between offsets of magnitude $O(h)$ and the charts are valid by first crossing.

After (4) we in fact keep $y>T$ through the rest of the two words, if $g$ was chosen large enough. On a nonnegative run set $z=W-1-y$. Its exact equation in each word is
$$
 z'=F(z)+A_\epsilon-D(g+f)-s(t).
$$
This formula includes a possible first output at which $y\le T$. Both coefficients are $O_{b,a,C}(g+1)$. By the gain estimate (3) of [LinearComparison](../comparison/LinearComparison.md), the increase in $z$ on a partial word of at most $T$ steps is $O_{b,a,C}((g+1)T)$, with the implied constant independent of $g$. Indeed the entry is at most $W$ and $\log(2+W/T)=O_{b,C}(g+1)$. For a shorter interval use monotonicity of $n\log(2+W/n)$ in $n$. Taking $g$ large makes the two increases together less than $Dh/2$ since $h\ge b^g T$. This proves the claim by first crossing. In particular a fresh negative offset at the beginning of the first word, or reached from its bottom cell, cannot lead to a new bottom cell in the second word after the reset.

## 3. Recording a crossing in a positive cell

Suppose a word begins at $jT\le y<(j+1)T$ with $j\ge0$. Until leaving this cell put $z=(j+1)T-1-y$. The rule (3) becomes
$$
 z'=F(z)+A_\epsilon-s(j)-s(t) .
$$
Since $j<b^{g+f}$, the coefficient is at least $A_0$. Thus the path cannot exit upwards in $y$ and by the end either $y=jT+O(k+1)$ or there is a first output $y<jT$. In the former case record the word endpoint. This takes $O(k+1)$ choices per cell. In the latter the undershoot is $O(k+1)$.

For $j\ge1$ take the first clock $t$ at or after that crossing with $s(t)\le p_0=A+27D$, or the word endpoint if earlier. Record the time and the offset. We claim
$$
 |y-jT|=O_{b,a,C}(k+1)
$$
up to and including this record. On the side $y<jT$ use $w=jT-1-y$, initially $O(k+1)$. While $0\le w<T$ the rule is
$$
 w'=F(w)+A_\epsilon-s(j-1)-s(t).
$$
If any intervening steps occur, their clocks lie in a single open gap between marks. By [SparseClocks, Section 2](SparseClocks.md), on this gap $s(t)=p_0+s(t-t_*)$ with $t_*$ the preceding mark. Thus the coefficient at the translated clock is at most $-27D$. On the other side, $z=y-jT$ for $0\le z<T$ satisfies
$$
 z'=F(z)+s(j)-A_\epsilon-s(T-1-t).
$$
Here too the coefficient is at most $-27D$. At either sign change the entry is $O(k+1)$ by the one-step bounds. ExplicitCeilings gives the claim on each portion, validating both local charts by first crossing. In particular the actual offset stays positive until recorded.

There are at most $\binom{k+p_0}{p_0}$ marked clocks below $T$. The number of cells is bounded by a constant, and each record determines a unique position at the common end of the two words, by determinism of the original map. Thus all paths starting a word in a positive cell can be counted using $O((k+1)^{p_0+1})$ records whenever they have not already been counted.

## 4. Why two words suffice

Only the bottom cell $j=0$ of the first word and a possible initial negative offset require special care. A path which remains in that cell has already been counted at the word endpoint. If it crosses below zero exactly at the end of the word, its negative offset has $O(k+1)$ possibilities, again sufficient. Otherwise the return (4) occurs by the beginning of the second word, including for a negative offset at $I$. Section 2 places the input of the second word in a positive cell. Section 3 applies, proving (2) with $p=p_0+1$. $\square$

The [integer checks](verify_secondary_compression.py) compare the two local cell rules and the signed return with direct physical iteration on smaller parameters. The numerical checks concern the identities. The proof of (2) uses the large fixed margins above.
