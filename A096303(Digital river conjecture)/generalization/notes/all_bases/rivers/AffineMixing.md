# Low residues with moving initial positions

Write $D=b-1$ and $s=s_b$. This note gives the distribution estimate used in [AffineWindows](AffineWindows.md). We allow a signed slope for the starting point. In particular the sum of the initial position and a multiple of the drift can have zero slope at one time. At that time we keep both possible carries across a cut. This gives an upper bound by a sum of probability laws, which suffices for the application.

## 1. Parameters and conclusion

Let $U$ be uniform on the integers in $[0,L)$, and set
$$
 l=\lfloor(\log_b L)/2\rfloor,\qquad w=\lfloor(\log_b l)/8\rfloor,\qquad
 n=\lfloor w^{1/8}\rfloor,\qquad B=b^{\lceil 2\log_b n\rceil},\qquad S=b^{\lceil24\log_b n\rceil}.
$$
All estimates are for sufficiently large $L$ at fixed $b\ge2$. Use integers $c\ne0$, $r\ge1$ with $H_0=1+|c|+r\le 2n^{1/8}$. Write $a_i=c+ir$ and suppose $C_i+a_iU$ is nonnegative throughout the input interval. Consider
$$
 Y_i=C_i+a_i U+\sum_{j<i}s(Y_j),\qquad 0\le i<n .
 \tag{1}
$$
In sums over time the indices begin at zero. Choose $k_0=\lceil C_b H_0^2\rceil$ as in [AffineCarries](AffineCarries.md), enlarging the constant so $a_k>0$ and $|a_i|\le a_k$ for $i\le k$ whenever $k\ge k_0$. Put $t=k_0+1$. Then $t<n/2$ eventually.

**Lemma.** For any event on the vector
$$
 \big((Y_i\bmod S)_{i<t},\ (Y_i\bmod B)_{t\le i<n}\big)
$$
its probability is at most the sum of at most eight probabilities plus $o_b(n^{-2})$, uniformly in the constants and slopes above. Each probability uses a law with some initial vector and an independent tail of uniform residues modulo $B$. In each such law, except with probability $o_b(n^{-2})$, every initial residue is at distance greater than $n$ from both ends of $[0,S)$.

We use a mixture of experiments for a given law. The terminal uniform law is identical in every component. We may drop choices when bounding a probability from above, or restore them with the incurred probability as an error. In particular, on guessing a carry we **do not condition** the remaining variables on the guess being correct. We sum upper bounds for the two guesses, using an extension of each experiment to the original independent variables. A guess giving no valid outcomes may be omitted.

## 2. Two large cuts

Here and below a cut at $P$ means Euclidean division by $P$, with remainder in $[0,P)$. As in [UniformWindows](UniformWindows.md), subdivide into intervals of length $P=b^l$ and a remainder of mass at most $P/L$. Absorb the left endpoints into $C_i$. Write $Q_i=\lfloor Y_i/P\rfloor$ and $E=nDl$.

On a piece where $Q_j$ for $j<i$ are fixed, cut
$$
 W_i=C_i+a_i U+\sum_{j<i}s(Q_j)
$$
at $P$. The missing contribution is nonnegative and at most $E$. For $a_i\ne0$ split into at most $|a_i|+2$ consecutive pieces according to the quotient of $W_i$ and discard the final $E$ residues, losing at most $E+1$ points per piece. This works in either direction. The quotient of $Y_i$ is now fixed. At a zero slope guess the quotient of $W_i$ or that quotient plus one. There is at most one zero slope. For each guess the number of pieces is $\exp(O(n\log(2n)))=b^{o(l)}$, and the discarded fraction is $b^{-l+o(l)}$. Identities on such pieces are asserted on the outcomes consistent with the guess.

Put $l_1=\lfloor l/3\rfloor$, $l_2=\lfloor2l/3\rfloor$, $P_1=b^{l_1}$. Keep full aligned blocks of length $b^{l_2}$ inside these pieces, losing at most $b^{-l/3+o(l)}$. Write
$$
 U=U_*+u+P_1 v,\quad 0\le u<P_1,\quad 0\le v<b^{l_2-l_1}.
$$
For the upper bound $u,v$ are independent uniform. With the preceding quotients fixed, apply the same cuts in $u$ to
$$
 C_i+a_i U_*+\sum_{j<i}s(Q_j)-P Q_i+a_i u .
$$
Add $a_i v$ to the resulting quotient, since it was omitted before division by $P_1$. Again at a zero slope allow a second binary guess, and otherwise discard the last $E$ residues. Thus the low part of $Y_i$ obeys
$$
 X_i=Y_i\bmod P_1=c'_i+a_i u+\sum_{j<i}\big(s(q_j+a_j v)+s(X_j)\big).
 \tag{2}
$$
Here $q_i+a_i v$ is the quotient of $Y_i\bmod P$ at $P_1$, and $c'_i+a_i u$ is the remainder of the displayed affine expression relative to the chosen quotient. The latter can be negative in a guessed case. Retain full aligned blocks of length $b^{\lfloor l/5\rfloor}$ for $u$. The same piece count bounds these losses by $b^{-\Omega(l)}$. For all choices, including inconsistent ones, define the high sums $s(q_j+a_jv)$ in (2) by reducing their arguments modulo $P/P_1$ first. This agrees on every valid outcome.

## 3. Independent high digits

For each pair $i<k$ with $k_0\le k<n-1$ reserve an equal number of disjoint blocks of $f$ digits of $v$, using the common $f$ of AffineCarries and leaving any remainder unused. There are $\gg_b l/(n^2 f)$ blocks per pair. All lie below the cut at $P/P_1$. At a block starting at position $j$, given the lower digits $v_{<j}$, use offsets
$$
 p_i=\lfloor(q_i+a_i v_{<j})/b^j\rfloor
$$
for the entire list of coordinates. Apply the switch of AffineCarries for the reserved pair, using a deterministic selection. Expose whether the actual block has either of its two values. If it does, leave the choice between them hidden, otherwise expose the block. Process from low to high. The upper quotients transmitted to later blocks agree by (1) of that note, even for negative coefficients, so subsequent choices do not require the hidden bits.

For each pair the success count is binomial with mean at least
$$
 c_b\,l b^{-f}/(n^2 f)=l^{1-o(1)} .
$$
Indeed the conditional probability of success given all earlier tests is always $2b^{-f}$. Except with probability $l^{-1+o(1)}$, every count reaches at least half its mean by the variance bound and a union bound. Each vector of digit changes has coordinates bounded in absolute value by $Df$. Among the successes for each pair retain those with a most frequent vector. There are at most $(2Df+1)^n=l^{o(1)}$ vectors, so each retained count $J_\nu$ is at least $l^{1-o(1)}$, where $\nu$ indexes the pairs.

Expose the remaining digits except for these orientations. They are independent fair bits conditional on the exposed data, since all changes of orientation preserve this data. In particular
$$
 s(q_i+a_i v)=h_i+\sum_\nu\delta_{i\nu} Z_\nu,\qquad
 Z_\nu\sim{\rm Bin}(J_\nu,1/2)
$$
with independent counts. This step uses the fixed high modulus from Section 2. Write $b_{i\nu}=\sum_{j<i}\delta_{j\nu}$. For every targeted pair $(i,k)$ we have
$$
 a_i b_{k\nu}-a_k b_{i\nu}\ne0 \quad\text{for its own column }\nu . \tag{3}
$$
Thus the rows $L_i=(a_i,(b_{i\nu})_\nu)$ are all nonzero, including any row with $a_i=0$, by pairing that early row with $k_0$. Their absolute row sums are $O_b(n^4 f)$, a deliberately loose bound.

Let $Q=b^w$. Average each binomial mass on aligned intervals of length $Q$, extending by zero outside its support. This costs at most $O(Q/\sqrt{J_\nu})$ per variable in total variation, by unimodality and the central binomial bound as in UniformWindows. The total cost is $l^{-3/8+o(1)}$. Condition on the aligned intervals, writing $Z_\nu=z_\nu+V_\nu$. Now all $V_\nu$ are independent uniforms below $Q$ and independent of $u$. Only the identities on valid original outcomes are needed. The averaged experiment may use the affine expressions for every choice, including points added by averaging.

## 4. A smaller cut

Put $u=u_0+U'$ with $Q\mid u_0$ and $0\le U'<Q$, and write $\mathbf V=(U',(V_\nu)_\nu)$. In (2) the expression for $X_i$ is now
$$
 A_i+L_i\cdot\mathbf V+\sum_{j<i}s(X_j),\qquad
 A_i=c'_i+a_i u_0+\sum_{j<i}h_j+\sum_\nu b_{i\nu}z_\nu .
$$
Take $P_2=b^{\lceil4\log_b l\rceil}$. The distance from $A_i$ is bounded on valid outcomes by
$$
 R_*=Q\max_j\|L_j\|_1+nDl=O_b(l^{1+o(1)}).
$$
Before exposing $u_0$, its residue modulo $P_2$ is uniform on multiples of $Q$ by the aligned blocks of Section 2. For $a_i\ne0$ discard $A_i\bmod P_2$ within $R_*$ of either end. The spacing bound costs $O((R_*+|a_i|Q)/P_2)$ per coordinate. For the zero coefficient the interval $[A_i-R_*,A_i+R_*]$ meets at most two quotient blocks. Guess which one to use. This is the third and last binary guess.

Expose $u_0$ and denote the selected quotients by $q'_i$. The final low residues are given by the recursion
$$
 W_i=\left(D_i+L_i\cdot\mathbf V+\sum_{j<i}s(W_j)\right)\bmod P_2,
 \qquad D_i=A_i-P_2 q'_i+\sum_{j<i}s(q'_j). \tag{4}
$$
For an inconsistent choice use zero for the digit sum of any negative quotient. This defines the experiment everywhere and agrees with $Y_i\bmod P_2$ on valid outcomes. The moduli $S$ and $B$ divide $P_2$, and $P_2\le b^{40w}$.

For each fixed triple of binary guesses, all the products of uniform distributions just constructed have combined mass at most one. This follows at each subdivision by retaining only disjoint subintervals and by taking a single guess when there are two. The exceptional probabilities and total variation errors together are $o_b(n^{-2})$. A missing mass can be filled by an arbitrary law with initial residues in the middle of the range and an independent uniform tail.

Each row in (4) has a nonzero coefficient of magnitude $O_b(n^2 f)$. Thus modulo $S$ the affine part has point masses at most $O_b(n^2 f/S)$ by fixing the other variables. The remaining feedback is at most $40nDw$. The probability that any of the first $t$ coordinates is within $n$ of an end modulo $S$ is therefore
$$
 O_b\big(n(n+n w)n^2 f/S\big)=o_b(n^{-2}).
$$
This estimate needs no independence between feedback and the affine part.

## 5. Mixing a late coordinate in the presence of the others

We now work solely with (4) on a product of independent uniform digits. Put $P_0=b^{\lfloor w/2\rfloor}$ and $G_i=(D_i+L_i\cdot\mathbf V)\bmod P_2$. The same point mass bound modulo $P_0$ lets us discard a probability $O_b(n^3 f w/P_0)$ so no $G_i\bmod P_0$ lies within $40nDw$ of the upper end. Fix good digits below $P_0$ of every variable. There is no carry from the sum in (4) across $P_0$. Write
$$
 H_i=s(\lfloor G_i/P_0\rfloor).
$$
The digits of $W_i$ below $P_0$ are determined by $H_j$ for $j<i$ and the fixed low digits. For $k_0\le k<n-1$, $W_{k+1}\bmod B$ is $H_k$ plus a function of that same data up through time $k$. Thus it is enough to mix $H_k\bmod B$ jointly with the earlier **full** values $H_i$, $i<k$.

Choose an integer $H$ exceeding 2, all absolute row sums plus one and all absolute determinants in (3), with $H=n^{O_b(1)}$. Put $h=4H$, $a=a_k>0$, $\nu=\nu_b(a)$. Let $M$ be the least power of $b$ at least $100 b^3 n a h$ and $Q_*$ the least power of $b$ at least $100 b^4 n^2(1+a)^3 M^2$. In particular $b^{\nu+2}M$ divides $Q_*$. Use disjoint digit blocks of capacity $Q_*$ between the cuts $P_0$ and $Q$ in all variables. For a block let $\mathbf v$ be the vector of its digits, with first coordinate $u$, and put $p_i=c_i+L_i\cdot\mathbf v$, where $c_i$ is the corresponding block of $D_i\bmod P_2$. The incoming signed carry $z_i$ is bounded by $H$ in absolute value by the row sum bound.

Vary only $u$, adding $0,h,M,M+h$ in that order. Require the following:
* $u+M+h<Q_*$ and for $i\le k$, $p_i\bmod Q_*$ has distance greater than $H+a(M+h)$ from both ends.
* $p_k\bmod(b^{\nu+2}M)$ belongs to $[b^{\nu+1}M-ah+H,b^{\nu+1}M-H)$.
* For $i<k$, $p_i\bmod M$ has distance greater than $H+ah$ from both ends.

These conditions give the same outgoing carries at all four choices for every $i\le k$, since $|a_i|\le a$. At the earlier coordinates, shifting by $a_i h$ never crosses a multiple of $M$. Thus the digit sum has alternating difference zero in the order $+,-,-,+$. At the target it crosses once. If $y$ is the quotient in units of $M$ just before the crossing, $y+1$ has order $\nu+1$, and $y+a+1$ has order $\nu$. Digits below $M$ cancel. The alternating difference is therefore $D$, since the digit sum increment ending at $v>0$ is $1-D\nu_b(v)$. These assertions hold for every possible incoming carry.

For uniform $\mathbf v$, the target residue is uniform on a coset of index at most $a$ by the coefficient of $u$. Its test has probability $\gg_b ah/(b^{\nu+2}M)\gg_b 1/(na)$, since its interval has length at least $ah/2$ and $h$ is large. Conditional on a specified target residue, translate the pair of digits in columns $0,\nu'$ by $(b_{k\nu'},-a_k)$ modulo $Q_*$ for the separating column $\nu'$ of (3) for $(i,k)$. This preserves the target and adds the nonzero determinant to $p_i\bmod M$. Thus each earlier distribution is a mixture of uniform cosets of index at most $H$. The probability that any earlier test fails conditionally is at most
$$
 n(2ah+3H+4)/M<1/4 .
$$
The first set of conditions costs at most $O(n(1+a)M/Q_*)=o(1/(na))$ unconditionally, by the nonzero row coefficients and the choice of $Q_*$. Each point is in at most four possible foursomes. Greedy disjoint packing therefore gives a family of foursomes hit with probability $\gg_b1/(na)$.

## 6. The error after all coordinates

Use the finite Fourier argument of [TriangularDigits, Section 3](TriangularDigits.md). For clarity, the full earlier sums use modulus $T=40Dw+2$, and the target uses $B$. Expose the selected foursomes and all other digits. Incoming carries to the selected blocks are fixed by processing in increasing order. Each selected orientation is independent, with four equally likely choices. For any frequency nonzero on the target, the alternating product of the four character values is $\exp(2\pi i jD/B)$ for $j\not\equiv0\bmod B$. Its distance from one is at least $4/B$ by coprimality. Two character values must then be at least $2/B$ apart, so the modulus of the average is at most $\exp(-c_*/B^2)$ with $c_*>0$ absolute.

There are $\gg_b w/\log(2n)$ independent block tests as $Q_*=n^{O_b(1)}$. Average the product bound over their successes. Fourier inversion as in TriangularDigits bounds the total variation error of replacing the target residue by a fresh uniform value by
$$
 T^k B\exp\left(-\frac{c_b w}{na B^2\log(2n)}\right).
$$
Indeed the coefficients at zero target frequency are unchanged. Here $a\le 2n^{9/8}$ for large $n$, $B<bn^2$ and $w\ge n^8$. The negative term in the logarithm has magnitude $\gg_b n^{15/8}/\log(2n)$, dominating $O_b(n\log w)$. Hence the error beats any fixed inverse power of $n$.

Project to the earlier residues, retaining modulus $S$ for the initial ones, and the next residue modulo $B$. Sum the errors from $k=n-2$ down to $k_0$, so that later coordinates have already been replaced by independent uniforms. Average over the low digits, restoring all previous exceptions with their stated probability costs. This proves the upper estimate in Section 1. $\square$

The [integer examples](verify_affine_mixing.py) test the last switch with signed coefficients, zero slopes and composite bases. The analytic estimates do not rely on a numerical cutoff.
