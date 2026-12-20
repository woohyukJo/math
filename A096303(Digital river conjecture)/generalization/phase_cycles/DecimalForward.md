# A forward bound for the decimal phase of 3

Let $s=s_{10}$, $F(x)=x+s(x)$. Consider nonnegative inputs with
$$
 x_{i+1}\le F(x_i)-s(i)-d,\qquad
 x_i-i-1-d\equiv p(-1)^i\pmod9. \tag{1}
$$
Here $d\ge0$ is constant. The congruence is required at each state. A path can start or restart at any time with a nonnegative value no greater than a given floor $H$. A negative output ends a path. The result holds for either
$$
 p=3,\quad d\ge0,\qquad\text{or}\qquad p=6,\quad d\ge1 .
$$
At $p=6,d=0$ there are unbounded paths even for fixed small $H$, by [the exit theorem](DecimalExit.md). This difference will allow two starting phases to be put on the same clock.

**Proposition.** For $r\ge3$ put $H=10^r$ and use the following parameters.
$$
\begin{array}{c|cc}
 & a & L\\\hline
 r=3&4&8\\
 r\ge4&2r+3&2a+1
\end{array}
$$
The peak is strictly less than $2\cdot10^a$. At each $10^n$ with $n\ge L$ the value is at most $H$, if present. In particular both a peak bound and a sufficient block length grow at most polynomially in the entry bound.

**Two translations.** Write $\epsilon=0$ for phase 3 and $\epsilon=1$ for phase 6. Replacing $i$ by $j=i+\epsilon$ and $d$ by $d-\epsilon$ reduces to phase 3 by $s(i+1)\le s(i)+1$. Next write $d-\epsilon=9m+\delta$, $0\le\delta\le8$. While $y=x-\delta\ge0$ it satisfies
$$
 y'\le F(y)-s(j),\qquad y-j-1\equiv3(-1)^j.
$$
This uses $F(y+\delta)\le F(y)+2\delta$. If $x<\delta$ then $F(x)<2\delta$, so no crossing up to $\delta$ is possible without a restart. We can therefore prove the peak just for $p=3,d=0$ and add 8. Return at exact clock powers will be proved on the original variables.

## 1. A short estimate

First use a local clock $t=0,\ldots,99$ with cost $s(t)+l$ and phase 3 as in (1). In addition to the usual input, permit any injection bounded above by $34-l-s(t)$ **as an output** with the correct residue. For $l=0$ allow an initial input at most 30. For $l\ge1$ allow an initial input at most 68. We claim
$$
\begin{array}{c|cc}
l &\text{peak}&\text{end}\\\hline
0&122&50\\
\ge1&130&23
\end{array}
$$

Write $t=10q+u$. The table advances ten steps with total prefix cost $b=q+l$, starting at the ceiling in the middle column. For $l=0$ read lines $0,\ldots,9$ and for $l=1$ read lines $1,\ldots,10$.

| $b$ | Input ceiling | Outputs at $u=0,\ldots,9$ |
|---:|---:|---|
|0|30|26, 33, 37, 44, 48, 55, 59, 66, 70, 68|
|1|68|81, 88, 101, 99, 112, 110, 105, 103, 98, 105|
|2|105|109, 116, 120, 118, 122, 120, 115, 113, 108, 106|
|3|106|110, 108, 112, 110, 105, 103, 98, 105, 100, 89|
|4|89|102, 100, 95, 102, 97, 104, 99, 106, 101, 90|
|5|90|94, 101, 96, 103, 98, 105, 100, 89, 93, 91|
|6|91|95, 102, 97, 104, 99, 106, 101, 90, 85, 83|
|7|83|87, 94, 98, 105, 100, 89, 93, 91, 86, 84|
|8|84|88, 95, 99, 106, 101, 90, 85, 83, 78, 76|
|9|76|80, 78, 82, 80, 75, 73, 68, 66, 61, 50|
|10|50|45, 43, 38, 36, 31, 20, 15, 13, 8, 15|

To read an entry, let $v$ be the largest allowed input at or below the preceding ceiling with residue $u+1+b+3(-1)^u$. Take $\max(34,F(v))-b-u$, rounded down to residue $u+2+b-3(-1)^u$. For example the top left calculation has $v=22$ and rounds $34$ down to $26$. Monotonicity on a residue class below 1000 follows from the at most two carries in adding 9. For $l>1$ subtract the representative of $l-1$ in $[0,8]$ from the state, exactly as in the second translation. An injection still obeys the bound for $l=1$. This proves the claim.

## 2. The first pivot

For phase 3 and $d=0$ with restarts at most 1000 put $P=10000$. The first 100 steps cannot reach $P$ since $1000+36\cdot100<P$. At clock $i=100q+t$ with $q\ge1$, the excess $z=x-P$ while nonnegative obeys the preceding comparison with $l=s(q)-1$. An entry from below satisfies
$$
 z'\le35-s(i)=34-l-s(t)
$$
by $F(P-1)=P+35$. The phase translates to $z-t-1-l\equiv3(-1)^t$. If $l=0$ the block either is the first one or follows a block with $l\ge1$, since $q$ is a power of ten. Accordingly its input is absent or at most 23. All remaining blocks have input at most 50. The short estimate gives $x\le10000+130$ throughout. Including the two translations, the original peak is at most $10138$.

For the last 2000 steps before $10^n$, $n\ge8$, the clock cost is at least $9n-28\ge44$ by complementation. All state digit sums are at most 36. Thus a surviving path falls by at least 8 per step between restarts. This proves the return to 1000.

## 3. Increasing the floor

Take $r\ge4$, $P=10^{2r+3}$, $a=2r+3$, and put
$$
 r'=\max(3,\lceil\log_{10}(9a)\rceil).
$$
Use $a',L'$ for the parameters at $r'$. Then $r'<r$ and
$$
 10^r+9a\,10^{L'}<P,\qquad 2\cdot10^{a'}+8<P. \tag{2}
$$
For $9a\le1000$ these follow from $a\ge11$, $L'=8$, $a'=4$. Otherwise $r\ge55$, and $r'\le3+\log_{10}r$, $L'=4r'+7$. Thus $L'+\log_{10}(18a)<2r+3$ by the inequality at 55 and increasing margin thereafter.

In the translated phase 3 comparison at cost zero, the first inequality of (2) prevents the pivot from being reached by $10^{L'}$. Beyond this clock concatenate blocks of length $10^{L'}$ with nonzero prefix. On $i=q10^{L'}+t$ the excess over $P$ obeys (1) in the variable $t$ with phase 3 and extra cost $s(q)-1\ge0$. A crossing from below injects at most $9a\le10^{r'}$. The last output of a block obeys the same residue as the first input of the next one, interpreted with its new prefix. By induction every block returns the excess to at most $10^{r'}$ and its peak is below $2\cdot10^{a'}$. After restoring the translated variables this proves the peak bound by (2).

During the final $P$ steps before $10^n$, $n\ge2a+1$, the clock cost is at least $9(a+1)$. Each state below $2P$ has digit sum at most $9a+1$. This leaves a loss of at least 8 per step between restarts, proving the return. $\square$

**Late entry.** For either phase at cost $d=0$, paths that only enter at clocks $i\ge10^L$ with size at most $H$ have the same peak bound. Cut there into blocks of length $10^L$. Their prefix costs are positive, so (1) applies to every block with either phase and returns to $H$ at the end. For $x'=F(x)+1-s(i)$, the same assertion holds for phase $x-i\equiv3(-1)^i$, since the translated costs $s(q)-1$ are nonnegative. No such deduction is made for $x-i\equiv6(-1)^i$ in this last update.
