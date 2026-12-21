# A prescribed first meeting of two phases in base seven

Let $T_e(x)=F(x)+e$, where $F(x)=x+s_7(x)$, and write $s=s_7$. A common point of two strictly increasing orbits is their **first meeting** if it is the least common value. The two visit times need not be the same.

**Theorem.** For every fixed $e\ge0$ there are arbitrarily large $x$ with $x+e\equiv2\bmod6$ such that the first meeting of $x,x+2$ occurs at times $R,R+1$ in either prescribed order, where $R$ is a power of seven and
$$
 R\sim (6/7)\log_7 x .
$$
Through time $R$ the displacements on both paths are $7R+O(\log R)$ per step. At time $R$ the gap is between $(6/7-o(1))R$ and $(1+o(1))R$. At the very next update the lower position hits the upper position exactly.

The positions can be chosen so that **every** $z$ in $[x-37,x+3]$ with $3\nmid z+e$ visits this same meeting point at time $R$ or $R+1$, according to its shifted residue modulo 3.

These are particular families of starts. They are not known to represent all incoming orbits. The bounds on the number of classes from [SevenHand](SevenHand.md) remain $2\le R_7(e)\le3$.

## 1. The side of the boundary

Use the notation $K,U,h,R,P,d$ of [SevenSeparation](SevenSeparation.md) and set $B=RP$. Until the first crossing of $B$, use $T_d$ on the two local starts $R+U,R+U+2$. The estimates of that note put both paths in the bands
$$
 iP-o(R)\ \le X_i\le\ iP+R+o(R),\qquad 0\le i\le R. \tag{1}
$$
On the first chart this follows from $-O(K^2)\le v_i<R$ before the exit. The other chart has polynomial errors in $h$. These bands are pairwise disjoint for different $i$. In particular both positions at time $R-1$ are below $B$.

We need the sign of the small error on the path that reaches a checkpoint. Let $a$ be its first clock with $v_a\ge R$. We have $a<R$. Indeed, if the first attainment were at $R$, its input would be $v_{R-1}=R-l$ for $1\le l\le R$, since a negative input cannot produce such a crossing. Its output would be $R-l+1-s(l-1)$. To reach $R$ we would need $l=1$, contrary to $v_{R-1}-(R-1)\equiv2$ or $4\bmod6$.

Use $w_i=iP-1-X_i$ from clock $a$. For clarity, the exact rules from SevenSeparation are
$$
 w_{i+1}=
 \begin{cases}
 F(w_i)-5-s(i-1),&w_i\ge0,\\
 w_i+K+1-s(-1-w_i)-s(i),&w_i<0.
 \end{cases}
$$
Choose a polynomial number of final steps larger by a factor $h$ than the polynomial bound on $|w|$. On these steps $s(i-1),s(i)\ge K-O(\log h)$, by complementation. Every nonnegative input loses at least $K-O(\log h)$ and every entry from a negative input is at most $O(\log h)$. If $a$ lies in this segment, $w_a\le K-s(a-1)=O(\log h)$ by (2) of SevenSeparation and $F(R-1)=R-1+K$. Thus any nonnegative input at clock $R-1$ is $O(\log h)$ and produces $w_R<0$. A negative input at $R-1$ gives $w_R=w_{R-1}+1-s(-1-w_{R-1})\le0$. Equality would give $X_R=B-1$, with $X_R+d\equiv0\bmod6$, which is excluded.

Consequently the two positions at clock $R$ are
$$
 B+u,\quad B+v,\qquad
 0\le u\le O(K),\quad
 (6/7-o(1))R\le v\le R+O(K^2). \tag{2}
$$
Both are actual first arrivals at or above $B$. The identity of the smaller one alternates by [SevenDelay](SevenDelay.md).

## 2. Choosing the next drift

Take
$$
 d'=v-F(u).
$$
By (2), $e<d'<d+1$ at large levels. At clock $R$ the two shifted residues modulo 6 are still the two nonzero even residues. They are doubles of one another, so
$$
 B+v+d\equiv 2(B+u+d)\pmod6.
$$
As $B\equiv1\bmod6$ and $F(u)\equiv2u\bmod6$, this gives $d'\equiv d+1\bmod6$. Choose
$$
 \tau=(d+1-d')/6,\qquad M=N7^\tau-1
$$
where $N$ is the smallest positive integer of digit sum $d'-e$. Its units digit is nonzero. Hence
$$
 s(M)+e=d,\qquad s(M+1)+e=d'.
$$
Set $x=MB+R+U$. For all inputs up to time $R-1$, (1) ensures that $T_e$ acts on these translates by $T_d$ on the local coordinate. At clock $R$ the true positions are $(M+1)B+u,(M+1)B+v$. A single update from the first gives the second since $F(u)+d'=v$.

There was no earlier common value. Equal times are excluded by the distinct residues modulo 3, and unequal times up to $R$ are excluded by (1). Strict increase now gives the first meeting as claimed. The same choice of prefix gives $x+e\equiv2\bmod6$ and
$$
 \log_7 x=2h+1+\tau+(d'-e)/6+O(1)=7R/6+O_e(h).
$$
The step estimates through time $R$ hold by the digit bounds below $B$. These prove the assertions for the pair.

## 3. An interval on the same two paths

Use the second starting pair $(36,397,5)$ of SevenDelay and take at least one step of its recursion. The relevant part of the first $J$ steps of a lift from $(K_*,U_*,c_*)$ acts on the low coordinate by
$$
 z\longmapsto F(z)-c_* .
$$
The same statement holds if $z$ is changed by any of the small amounts below, since the displayed calculation keeps it in $[0,J)$. Throughout $[U_*-37,U_*+3]$ the fixed prefix above the bottom coordinate $397$ has digit sum $c_*-5$. Indeed each lift adds the digits of $J-1$ above a disjoint suffix. Thus the low coordinate between 360 and 400 follows $f(z)=F(z)-5$ until it joins the cycle $397,399$.

For the aligned inputs, the entire check is the chain
$$
 361,363,367,369,373,375,379,381,385,387,391,399,397,399
$$
and $f(393)=391$. The other allowed inputs are $360,364,366,370,372,376,378,382,384,388,390,394,396,400$. Their images in order are
$$
 361,\ 363,\ 367,\ 375,\ 373,\ 381,\ 379,\ 387,\ 391,\ 393,\ 397,\ 393,\ 397,\ 399 .
$$
All land on the displayed paths. The two phases of the cycle are distinct modulo 3. As differences double modulo 3, the time within the cycle agrees with that of the original start of the corresponding residue. Hence each additional orbit coincides at equal times with one of the two principal orbits by step 12. This happens well before $R$ and before the change of prefix. This proves the interval assertion. $\square$

The adjustable carry works here because the two first arrivals differ by a positive fraction of $R$, while the old drift is about $7R$. To use the same pair for global coalescence one would still need to control entries before the block with prefix $M$.
