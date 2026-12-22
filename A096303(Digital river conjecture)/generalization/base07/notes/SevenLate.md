# Entry by one forty-ninth of the clock at coefficient two

Let $s=s_7$, $F(x)=x+s(x)$, $B=7^n$, $n\ge2$, $K=6n$. We prove an exit result for an entry which can occur at a positive fraction of the full clock. It uses both lower estimates of [SevenCheckpoints](SevenCheckpoints.md).

**Theorem.** Take $\epsilon=0$ or 1. On $-B\le x<B$ use the signed map
$$
 x'=\begin{cases}
 F(x)+2-s(i),&x\ge0,\\
 x+K+1+\epsilon-s(-1-x)-s(i+\epsilon),&x<0,
 \end{cases}
 \qquad x-i+1\equiv(-1)^i p\bmod6,\quad p=2,4. \tag{1}
$$
A nonnegative input at any index $0\le i\le B/49$ reaches at least $B$ by clock $B$, staying strictly above $-B$ up to that event. Both rules preserve the phase condition as the clock advances by one.

The case $\epsilon=1$ applies at a repeated physical row. The case $\epsilon=0$ appears in the induction after subtracting the same power from both coordinates.

## 1. The first subinterval

Write $Q=B/7$, $R=B/49$, $m=n-2$, $H=6m$ so $R=7^m$. A state with $x\ge i-1$ is a checkpoint in Section 2 of SevenCheckpoints and gives the desired conclusion immediately, provided it is reached by a clock less than $B$. We stop as soon as this happens. For $n=2$ this covers all starts.

We first reach clock $R$, unless a checkpoint occurred earlier. While $x<0$ use $r=-1-x$. On inputs $i<R$ the entry and continuation inequalities are
$$
 r'\le H-3,\qquad
 r'\le F(r)-13-s(R-1-i)
$$
respectively. These follow from $s(i+\epsilon)\le s(i)+\epsilon$ and $s(i)=H-s(R-1-i)$. For $1\le m\le6$, $r\le H-3$ persists since the digit sum through 33 is at most 10. At $i=R$ a negative input then gives $r'\le F(r)-K\le-5$, hence a nonnegative state at clock $R+1$.

For $m\ge7$ use (1) of SevenCheckpoints with ceiling $V$ on the displacement $r+1$. At $i=R+j$, $0\le j\le10$, the upper rule while $x<0$ becomes $r'\le F(r)-K+s(j)$. Thus by clock $R+10$ we have a nonnegative input. These estimates validate the negative coordinate range. In particular $V<R$ in this last case.

## 2. The two small scales

For $n=3,4$ we have obtained a nonnegative input by $R+1$, at $R$ or $R+1$ if not already finished. Propagate a scalar lower bound $D$ starting at 0. At each step take
$$
 D'=\min_{z\ge D,\ z-i+1\equiv(-1)^i p\bmod6}F(z)+2-s(i).
$$
Only inputs up to the first candidate value of $F$ need to be tested since $F(z)\ge z$. The resulting bounds stay nonnegative. The middle column gives the values at successive multiples of 7 strictly after entry and before the final column.

| $n$, entry, $p$ | Ends before the checkpoint | Checkpoint $(i,D)$ |
|---|---|---|
|3, 7, 2| |$(8,9)$|
|3, 7, 4| |$(9,10)$|
|3, 8, 2| |$(10,11)$|
|3, 8, 4| |$(9,10)$|
|4, 49, 2|27,48|$(66,67)$|
|4, 49 or 50, 4|23,52,61|$(73,74)$|
|4, 50, 2|15,42,53,50,43,40,39,72,101,110|$(122,123)$|

This proves both starting scales.

## 3. From the first power to the second

Suppose $n\ge5$ and use induction on $n$. We continue under the assumption that no global checkpoint has yet occurred. On clock $i=R+j$, $0\le j<6R$, the nonnegative rule has coefficient 1 on $j$. The phase is preserved up to interchange. At a nonnegative input with $x\ge j$, [SevenHand](SevenHand.md) forces a hit of $6R$ by $i=Q$.

For $m\le6$ the entry at $R$ or $R+1$ suffices for this test. At the latter clock a zero input is excluded by the phase. For larger $m$ the possible lagging entries $0\le x<j\le10$ also work. In fact they reach a local checkpoint or a negative output at least $-5$ by $j=23$. This follows from the base-seven local lag calculation at the end of [OrderTwoReturn](../../all_bases/notes/comparison/OrderTwoReturn.md). For an explicit check, group the possible $x$ at the first clock $j$ as follows, and apply $x'=F(x)+1-s(j)$ until reaching either alternative.
$$
 \begin{array}{c|ccccccccc}
 j&2&3&4&5&6&7&8&9&10\\\hline
 x&0&1&0,2&1,3&2,4&3,5&0,4,6&1,5,7&0,2,6,8
 \end{array}
$$
For a negative output the next use of (1) gives a checkpoint since $K\ge54$, $s(j)\le 8$ for $j\le23$, and $s(R+j+\epsilon)\le1+s(j)+\epsilon$. This establishes the same hit of $6R$.

From this hit up to clock $Q$ consider the possible deficit $r=6R-1-x\ge0$. On the input before a fall below $6R$ we have $6R\le x<7R$ by the absence of a global checkpoint. Thus the entry and continuation bounds are
$$
 r'\le H-3-s(Q-1-i),\qquad r'=F(r)-1-s(Q-1-i). \tag{2}
$$
Indeed $s(6R-1-r)=5+H-s(r)$ when $r<R$, while $s(i)=H+6-s(Q-1-i)$. At $i=Q+j$ the continuing rule becomes
$$
 r'=F(r)-H-6+s(j),\qquad 0\le j\le10. \tag{3}
$$
For $m\ge5$ use (1) of SevenCheckpoints again to get $r<R$ and return to $x\ge6R$ by $j=10$. For $m=4$ the bound $1+A_{-1}(49)\le86$ applies to $r+1$, well below $R$. With $s(r)\le13$ each positive displacement decreases by at least $24+6-13-6=11$ in (3), using $s(j)\le6$ on $0\le j\le9$, so ten steps suffice.

For $m=3$ the same ceiling applies and a sharper return time is useful. In the last 343 inputs before $Q$, use (2) from initial ceiling 85 on $r$ or with the state absent. The first nine successive upper values under the unrestricted maximum on $F$ are $75,66,55,46,41,38,33,24,13$. The remaining five in that group of fourteen end at 4. Section 3 of [SevenExit](SevenExit.md) now gives $r_Q\le27$ when present by its three seven-step bounds. Formula (3) gives the upper values $12,-5$, so we are at $x\ge6R$ by $j=2$.

## 4. The induction inside the second subinterval

We have a clock in $[Q,Q+10]$ with $x\ge6R$, using only $[Q,Q+2]$ if $m=3$. On $i=Q+j$ and $6R\le x<Q$, the excess $z=x-6R$ satisfies exactly
$$
 z'=F(z)+7-s(j).
$$
Section 3 of SevenCheckpoints forces attainment of $R$ by $j=R/7$, using its $T=49$ clause when $m=3$. This means that $x\ge Q$ at a clock $Q+j$ with $j\le Q/49$. If the input above was already at least $Q$, take that very clock.

Now subtract $Q$ from position and clock. Until $x$ reaches $2Q$, the new state $y=x-Q$ obeys
$$
 y'=\begin{cases}
 F(y)+2-s(j),&0\le y<Q,\\
 y+6(n-1)+1-s(-1-y)-s(j),&-Q\le y<0.
 \end{cases}
$$
The phase condition is the same up to interchange. This is (1) at scale $Q$ with $\epsilon=0$. By induction the state stays above $-Q$ and reaches $Q$ by clock $j=Q$. All formulas are thus valid, since $x$ stays positive during the copy. We have obtained $x\ge2Q$ by $i=2Q$. This is a global checkpoint, completing the induction. $\square$
