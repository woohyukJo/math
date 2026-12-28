# Which binary periods can avoid the fast test?

**Status.** Conditional hand proof with two finite arithmetic certificates. The hypotheses use a common early comparison and bounds on the distances between coefficients. There is **no individual phase test** in the hypotheses. We give a short list of patterns where the argument may fail.

Let $b\ge128$, $D=b-1=2^\alpha m$ with $m$ odd, and $T_e(x)=x+s_b(x)+e$ for fixed $e\ge0$ and $x+e>0$. For a nonzero doubling label of $x+e\bmod m$, take its **negative stable lift** $\mathcal P$ modulo $D$, divisible by $2^\alpha$. All the binary tests below are on this lift. Let $\sigma$ be doubling and $\ell=Gu$ the period, with $G\mid b^\infty$ and $\gcd(u,b)=1$. On the orbits $\mathcal P_i$ of $\sigma^G$ in doubling order let $c_i$ be the exact finite-peak threshold and $g_i$ the first coefficient for the line of speed $b$. Use $c=\min_i c_i$.

## 1. Conclusion

Assume
$$
 \begin{gathered}
           c_i\in\{c,c+1\},\qquad 0.22 b\le g_i-c\le0.60 b,\\
  \max_i c_i\le C\le\min(c+1,\lceil b/3\rceil)
          \quad\text{with common early exit at }C .                 \tag{1}
 \end{gathered}
$$
The common condition is [WeightedBridge, Section 1](WeightedBridge.md). It concerns all sufficiently large powers, from clocks zero or one allowing a bounded initial sign loss, and from a fixed finite range of clocks with sufficiently large initial height. The test that all $g_i$ be within $0.08 b$ of each other in [DenseEntry, Section 5](DenseEntry.md) is not needed here.

**Theorem.** Under (1) every pair of trajectories of the label meets, at possibly different times, for every drift, except possibly in the following cases.

1. The repeating binary expansion of a fraction $x/D$, $x\in\mathcal P$, has just one zero in its least period. Equivalently $2^\ell-1$ divides $D$ and $\mathcal P$ consists of the residues $-2^jD/(2^\ell-1)$.
2. $D=y(2^r+1)$ with $y=1$ or $2$, and the cycle contains $y$. It consists of $\pm 2^j y$, $0\le j<r$.
3. One of the 41 cycles in Section 5.

In particular under (1) every label of period greater than $2\lceil\log_2 D\rceil$ meets at $b\ge547$. Only $b\le546$ occurs in the third case. This is not a claim that the exceptions fail to meet, or that the coefficient and common exit hypotheses are automatic.

## 2. A necessary consecutive test

Take $W=1$ in [LaunchRectangles](LaunchRectangles.md), with $N$ chosen below. For $C=c$ the theorem follows immediately since every $v_i=0$. Otherwise $\Delta=1$, and the weight requirements reduce to
$$
 L_r r^{\lceil0.22 b\rceil}\le1,\qquad
       r^{-N-2}+r^b<1+r,\qquad N+5\le b,\qquad 0<r<1.               \tag{2}
$$
Here $L_r=\sum_{i=0}^D r^i$. The fast margin follows from $c\ge1-\lceil3b/8\rceil$ by [UpperDigit](../comparison/UpperDigit.md). Also $g_i-c_i\ge0.22 b-1>4$. All the assumptions used in [AdjacentFast, Section 3](../comparison/AdjacentFast.md) therefore hold.

Put $L=\max\{x\in\mathcal P:2x<D\}$. A failure gives a string of $N$ successive rotation orbits with integers $\gamma_i=g_{i+1}$ satisfying
$$
 \begin{gathered}
         6\le\gamma_i\le L+2,\qquad
            \gamma_{i+1}\ge\gamma_i-1,\\
            x\le\gamma_i\quad\text{or}\quad
                 2x-D+1\ge\gamma_i\qquad(x\in\mathcal P_i).          \tag{3}
 \end{gathered}
$$
The transition is required when both indices occur, including the closing edge if $N\ge G$. Along the actual period use the value for the corresponding orbit. Thus we can read $N$ successive **individual** representatives with these constraints, or the entire circular period if $N\ge G$.

For $b\ge4096$ take $r=b^{-1/\lceil0.22b\rceil}$. It has $r>0.99$, $r^b<0.01$ and the first inequality in (2). For $4096\le b<65536$ take
$$
             N=\left\lfloor\frac b{5\lceil\log_2 b\rceil}\right\rfloor-2.
$$
Then $\log(r^{-N-2})\le(\log 2)/1.1<0.65$. For $b\ge65536$ set
$$
              R=\lceil\log_2 D\rceil,\qquad
                      N=\lceil 1.5R^2+24R\rceil .
$$
Again $\log(r^{-N-2})<0.65$. For $R=16,17$ use $R\le17$ in the numerator and the bound at $65536$ for $\log b/b$. For $R\ge18$ use the value of $\log b/b$ at $2^{R-1}$, giving a decreasing upper bound by increments of $R$. Since $\exp(0.65)<1.92$, (2) follows. For $128\le b<4096$ the first certificate in Section 5 chooses $r,N$ directly.

## 3. Runs of binary digits at large bases

Assume for Sections 3–4 that $b\ge65536$, so $D>144 R^2$. The bits read along the lift are $0$ for $x<D/2$ and $1$ for $x>D/2$. These are exactly the successive digits of $x/D$ in base two. Equality cannot occur since the reduced denominator is odd. There are no constant runs of length $R$, since both $x$ and $D-x$ are at least one. The first $R$ bits distinguish the representatives since $2^{-R}\le1/D$.

Call the first zero after a one a start, and write $y$ for its representative. At the preceding one the representative was $(D+y)/2$. Either
$$
       y\le 2(L+2)-D\le3,\quad\text{or}\quad
                       \gamma_{\rm prev}\le y+1.                   \tag{4}
$$
Call $y\le3$ small. For a small start the second alternative is impossible, so $\gamma_{\rm prev}\ge(D+y)/2$. There are at most two distinct small starts, since $y\equiv D\bmod 2$. At every zero its representative is at most its $\gamma$ by (3).

Take a last zero of a run, followed by $d-1\ge1$ ones and then another zero, with representatives $x$ and $y$ at those two zeros. We have $2\le d\le R$ and
$$
            y=D-2^{d-1}(D-2x),\qquad
                     y\ge x-d\quad\text{if }y>3 .                  \tag{5}
$$
The second inequality follows by (3) through the last one, then (4). We use this only when the indicated digits are in the tested interval. If $y>3$ begins two or more zeros, $y<D/4$ and
$$
          x-y\ge D(1/4-3/2^{d+2})\ge D/16>R ,
$$
a contradiction. Thus such a start is an isolated zero.

Write $z=D-2y$ for an isolated start $y>3$, so $0<z\le D/2$. Up to the next start use $d$ for the spacing, and $z'=D-2y'$ for that next start. Equation (5) reads
$$
         D+z'=2^d z,\qquad z'\le z+2R\quad(y'>3).                   \tag{6}
$$
After a small start the next start with $y'>3$, if immediately following it among starts, satisfies $z'\le4R+2$. This follows by (3) and (4) since the preceding ones of the two runs are at distance at most $2R$.

There are two useful consequences.

* If $z\le8R$ and the next two starts are both nonsmall, they must be equal. Indeed $z'\le10R$ and $z''\le12R$, and both $D+z'$ and $D+z''$ are divisible by powers of two greater than $12R$, by (6). Their difference has absolute value less than $12R$.
* If $z>8R$ and the next start is nonsmall and isolated, the following spacing cannot be shorter than $d$. Otherwise $2^d z\le1.5D$ but $2^{d-1}z'>D$, forcing $z'>(4/3)z$, contrary to (6).

We can now exclude $G>N$. In that case all $N$ consecutive tested representatives are distinct. Ignore the prefix through the first start and its gap to the second start, and the suffix from the last start. These use at most $6R$ bits, allowing a partial initial or final run. At each remaining start (5) applies to the preceding run, so all nonsmall starts are isolated. From the first small start or nonsmall start with $z\le8R$ onwards there are at most two small starts and at most two nonsmall starts in each of the at most three intervening or end strings. Otherwise the first consequence of (6) repeats a representative. The gaps from these at most eight starts cost at most $16R$ bits.

On the initial stretch left over, the spacings are nondecreasing by the second consequence. For any one spacing $d$, a string of equal spacings has total length less than $R+d$. Otherwise the length-$R$ words beginning at the first two starts of the string would coincide. Summing $R+d$ for $2\le d\le R$ gives less than $1.5R^2$. Thus $N<1.5R^2+22R$, impossible. If there are fewer than two starts the bound by the discarded end lengths alone suffices.

## 4. The circular period

We have $G\le N$, so (3) holds around the entire cycle. If there is no small start, every zero is isolated. If any $z\le8R$, the repetition in Section 3 means there is just one start in the least period. Otherwise the spacings are nondecreasing cyclically, hence constant. Again there is only one zero in the least period. This is case 1.

Suppose there is a small start. Put $w=D-2L$. From (4), $1\le w\le3$. At $L$ the next bit is one since $L\ge D/4$. Take the next start, say $y$. Thus for some $a\ge1$
$$
                          y=D-2^a w .
$$
We claim $y$ is small. Otherwise $z=D-2y\le w+2R$ by (5). Hence $D+z=2^{a+1}w$. If the following start $y'$ is small, $D-y'$ is divisible by a power of two at least $(D-3)/z>6R$, impossible since $D+z$ is divisible by a power of two at least $D/w>6R$ and their difference is $z+y'<6R$. If it is nonsmall, $z'=D-2y'\le z+2R$ and both $D+z$ and $D+z'$ are divisible by powers of two exceeding $6R$. Thus $z=z'$. This would give a cycle with only the one isolated zero, contradicting the small start.

We have $D=2^a w+y$, $1\le y,w\le3$, $y+w\le4$ by (4), with $y,w$ of the same parity. Two mixed cases must be excluded.

* If $y=1,w=3$, then $D=3\cdot2^a+1$. Starting from one, the first high representative is $2^{a+1}$ and the next start is $2^a-1$. This is nonsmall with $z'=2^a+3>4R+2$, impossible immediately after a small start.
* If $y=3,w=1$, then $D=2^a+3$. Starting from three, the first high representative is $3\cdot2^{a-2}$ and the next start $2^{a-1}-3$ has $z'=9$. A further nonsmall start would have $z''\le9+2R$ and $D+z''$ divisible by a power of two at least $D/9$. This and $D-3=2^a$ are divisible by a common power greater than $6R$, contrary to the difference $3+z''$. A further small start $y''$ would similarly force $y''=3$ by comparing $D-y''$ and $D-3$. But $D-y''$ must then be both $2^a$ and a positive multiple of nine.

Thus $y=w=1$ or $2$. This is case 2. Its stated period follows since modulo $2^a+1$ the first $a$ positive powers starting with one are distinct from their negatives and multiplication by $2^a$ negates them.

## 5. The two finite screens

For each orbit the middle condition in (3) reduces to an interval of possible $\gamma_i$. Start with $[6,L+2]$. A representative $x\le L+2$ imposes the lower bound $x$ since $2(L+2)-D+1<6$. Every larger $x$ imposes the upper bound $2x-D+1$. Intersect these bounds over the orbit. Write the two endpoints as $l_i,h_i$.

On a string use the smallest possible current value $v_i=\max(l_i,v_{i-1}-1)$, starting with $l_i$ at the first index. An upper bound violation excludes that string. For $N\ge G$ it suffices for the necessary test to make two full turns. For $N<G$ a linear scan uses
$$
              v_i+i=\max_{s\le j\le i}(l_j+j)
$$
for a string starting at $s$. Keep a deque of undominated lower bounds. When its first exceeds $h_i+i$, discard starts through that first index. A later lower bound at least as large as an earlier one always supersedes the earlier one for strings which still include it. Thus the scan finds whether any length-$N$ string can pass the inequalities.

* The [first screen](verify_binary_returns.py) checks (2) by outward integer rounding and applies this test to 57,180 cycles at $128\le b<4096$. It excludes 54,725. Of those left, 2,404 have one low bit, 10 are in case 2 and the following 41 are in neither family.
* The [second screen](verify_binary_returns.c) uses the formula in Section 2 for $4096\le b<65536$. Of 2,753,654 cycles it leaves only 37,276 in the first family and 8 in the second. Compile the C99 source with optimization and run without arguments. The arithmetic of the screen uses only bounded integers, shifts and comparisons of residues. Its test for the second family is that the least representative $y\le2$ divides $D$ and $D/y-1$ is a power of two.

Each row identifies cycles by their **least representative on the negative stable lift**, not by an arbitrary starting integer of the original river.

| Base | Period | Least representatives |
|---:|---:|:---|
| 147 | 9 | 2, 6, 18, 26, 34, 50 |
| 154 | 8 | 9, 27, 33, 57 |
| 186 | 36 | 1, 3, 5, 9, 19 |
| 210 | 10 | 19 |
| 210 | 18 | 11 |
| 210 | 90 | 1, 3 |
| 222 | 24 | 3, 5, 11, 55 |
| 231 | 11 | 50 |
| 246 | 12 | 21 |
| 258 | 16 | 3, 7, 11, 15, 23, 43 |
| 324 | 72 | 1, 3, 5, 9 |
| 366 | 36 | 13, 27 |
| 370 | 20 | 69 |
| 378 | 84 | 1, 3 |
| 546 | 36 | 1 |

This completes the classification under (1). The screens test the arithmetic necessities only and do not certify any comparison threshold or the common early exit. $\square$
