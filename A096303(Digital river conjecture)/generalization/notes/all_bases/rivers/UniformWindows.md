# Uniform local coalescence in every interval

Let $b\ge2$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$ and $T_d(x)=x+s(x)+d$. For an interval $I$ of $L$ consecutive nonnegative integers put
$$
 l=\lfloor(\log_b L)/2\rfloor,\quad
 w=\lfloor(\log_b l)/8\rfloor,\quad
 n=\lfloor w^{1/7}\rfloor,\quad B=b^{\lceil2\log_b n\rceil}.
$$
Use these parameters for large $L$.

**Theorem.** For all nonnegative integer drifts $d$ and gaps $g$ with $m\mid g$,
$$
 \frac1L\#\{x\in I:T_d^n(x)\ne T_d^n(x+g)\}
 \ll_b (1+g)(\log\log L)^{-1/14}. \tag{1}
$$
Both the location of $I$ and the size of $d$ are unrestricted, even as functions of $L$. Thus for each fixed permissible gap the exceptional starts have upper Banach density zero, uniformly in the drift. This density takes the supremum over intervals of a given length before passing to the limit superior over lengths.

This strengthens [LocalMeeting](LocalMeeting.md). Its finite-window coupling reduces (1) to approximate independence of the inputs from time zero to $n-1$ modulo $B$. We prove this uniformly for
$$
 Y_i=C_i+U+\sum_{0\le j<i}s(Y_j),\quad 0\le i<n, \tag{2}
$$
where the $C_i$ are arbitrary nonnegative integers and $U$ is uniform on $[0,L)$ in the integers. Take $C_i=\min I+i d$ for the river. The error in total variation will be $o_b(w^{-A})$ for every fixed $A>0$.

## 1. Cutting away arbitrary constants

Split $[0,L)$ into intervals of length $P=b^l$ and a remainder of probability at most $P/L$. Absorb the left endpoint into the $C_i$. Put $E=nDl$. As in [DigitSteering, Section 2](DigitSteering.md), on each interval where the preceding quotients $Q_j=\lfloor Y_j/P\rfloor$ have been fixed, split according to the quotient at $P$ of
$$
 W_i=C_i+U+\sum_{j<i}s(Q_j).
$$
Discard $W_i\bmod P\ge P-E$. There are at most two pieces by the unit slope, losing at most $2E$ points. The remaining low feedback is at most $E$, hence $Q_i=\lfloor W_i/P\rfloor$. After $n$ steps there are at most $2^n$ intervals and the total discarded fraction is at most $2^{n+1}E/P$.

Write $l_1=\lfloor l/3\rfloor$, $l_2=\lfloor2l/3\rfloor$, $P_1=b^{l_1}$. Keep full aligned blocks of size $b^{l_2}$ in these intervals, losing at most $2^{n+1}b^{l_2-l}$. On one block write $U=U_*+u+P_1 v$ with independent uniform $0\le u<P_1$, $0\le v<b^{l_2-l_1}$. Put
$$
 C_i+U_*+\sum_{j<i}s(Q_j)-P Q_i=P_1 q_i+c_i,\quad 0\le c_i<P_1.
$$
The left side is nonnegative by taking $U=U_*$. Discard $u$ for which any $(c_i+u)\bmod P_1\ge P_1-E$, at cost at most $nE/P_1$. Split the retained $u$ by the vector of $\lfloor(c_i+u)/P_1\rfloor$, leaving at most $n+1$ intervals. On each the recurrence becomes
$$
 X_i=Y_i\bmod P_1=c'_i+u+\sum_{j<i}\big(s(q'_j+v)+s(X_j)\big).
 \tag{3}
$$
Here $q'_i=q_i+\lfloor(c_i+u)/P_1\rfloor$ and $c'_i=c_i-P_1\lfloor(c_i+u)/P_1\rfloor$ are fixed, and $c'_i+u\ge0$. Keep full aligned blocks of size $b^{\lfloor l/5\rfloor}$ for $u$, at cost at most $2(n+1)b^{\lfloor l/5\rfloor-l_1}$. Conditional on such a block $v$ remains uniform and independent of $u$.

## 2. A simultaneous increase of all the high sums

Take $R=2n+1$, $f=R+2+\lceil\log_b(n+2)\rceil$. Divide the digits of $v$ from the bottom into groups of $n$ consecutive slots of length $f$, ignoring an incomplete last group. One group admits two assignments whose change increases **each** $s(q'_i+v)$ by an integer $\delta_i$ with
$$
 1\le\delta_i\le nDf . \tag{4}
$$
Determine the assignments from low to high, given the lower digits. In slot $i$, write $p_j$ for the quotient of $q'_j$ plus the already chosen lower part of $v$ by the current place value. Choose $0\le z<z+1<b^f$ such that
$$
 p_i+z\equiv b^R-1\bmod b^{R+1},\qquad
 \lfloor(p_j+z)/b^f\rfloor=\lfloor(p_j+z+1)/b^f\rfloor\quad(0\le j<n).
$$
There are $b^{f-R-1}>n+1$ candidates before the endpoint and at most one exclusion per $j$. Choose the least valid one. The switch from $z+1$ to $z$ adds $DR-1$ at $i$ and at least $-1$ elsewhere, with unchanged outgoing carries. Switch all $n$ slots together. The total at each coordinate is at least $DR-n$, proving (4).

At each group test whether its digits equal one of the two assignments, exposing them on failure and leaving the orientation hidden on success. Outgoing carries agree for the two choices, so subsequent tests do not depend on the hidden bits. The tests are independent of one another with probability $2b^{-nf}$, and conditional on the exposures all successful orientations are independent fair bits. The expected number of successes is
$$
 \left\lfloor\frac{l_2-l_1}{nf}\right\rfloor 2b^{-nf}=l^{1-o(1)}.
$$
Except for probability $l^{-1+o(1)}$ at least half this many succeed by the binomial variance bound. There are only $(nDf)^n=l^{o(1)}$ possible vectors in (4). Keep the orientations of a most frequent successful vector hidden and expose everything else. Thus
$$
 s(q'_i+v)=h_i+\delta_i Z,\qquad
 Z\sim{\rm Bin}(J,1/2),\quad J\ge l^{1-o(1)} .
$$
Here $h_i$ uses the first orientation at every retained group and does not depend on $u$.

Set $Q=b^w$. Extend the binomial probabilities by zero and average on each block of $Q$ consecutive integers starting at a multiple of $Q$. This changes total variation by $O(Q/\sqrt J)$ by unimodality and the bound on the largest binomial atom. Conditional on such a block write $Z=Z_*+V$ with $V$ uniform in $[0,Q)$ and independent of $u$. Use the same affine expression for the sums in the averaged experiment, including at any extra points past $J$. Work with the recursion on the right of (3) at those points. It always gives nonnegative values at most $2P_1$ for large $l$ by induction since $h_i=O_b(l)$, $Z\le l+Q$ and (4) holds. The possible extra points are covered by the total variation error.

## 3. A second independent variable

Write $u=u_0+U'$ where $u_0$ is a multiple of $Q$ and $U'$ uniform in $[0,Q)$. Put
$$
 a_i=\sum_{j<i}\delta_j,\qquad
 A_i=c'_i+u_0+\sum_{j<i}(h_j+\delta_j Z_*).
$$
Then $0=a_0<a_1<\cdots<a_{n-1}=O_b(n^3)$ and (3) becomes
$$
 X_i=A_i+U'+a_i V+\sum_{j<i}s(X_j).
$$
Set $P_2=b^{\lceil4\log_b l\rceil}$ and $R_*=(1+a_{n-1})Q+nD(l+1)$. Discard $u_0$ for which any $A_i\bmod P_2\ge P_2-R_*$. Since $u_0\bmod P_2$ is uniform on multiples of $Q$, the cost is at most $n(R_*+Q)/P_2$. Now expose $u_0$. For every $U',V$ the quotient of $X_i$ at $P_2$ equals that of $A_i$. Therefore $Z_i=X_i\bmod P_2$ satisfies
$$
 Z_i=D_i+U'+a_i V+\sum_{j<i}s(Z_j),\qquad
 D_i=(A_i\bmod P_2)+\sum_{j<i}s(\lfloor A_j/P_2\rfloor).
 \tag{5}
$$
Here $U',V$ are independent uniform in $[0,b^w)$ and $0\le Z_i<P_2\le b^{40w}$ for large $l$. We have $Z_i\equiv Y_i\bmod B$ in the original experiment.

## 4. Mixing with distinct slopes

We give the changes to [TriangularDigits](TriangularDigits.md) for (5). Put $W_i=D_i+U'+a_iV$ and $P_0=b^{\lfloor w/2\rfloor}$. Each $W_i$ is uniform modulo $P_0$ because the coefficient of $U'$ is one. Except for probability $O_b(n^2 w/P_0)$, none is within $40nDw$ of the upper end of its block. Fix good low digits of $U',V$ below $P_0$. Put $H_i=s(\lfloor W_i/P_0\rfloor)$. The residues up through $Z_k$ are determined by these low digits and $H_0,\ldots,H_{k-1}$, and $Z_{k+1}\bmod B$ is $H_k$ plus a function of that same information. The unconditional $Z_0\bmod B$ in (5) is uniform.

For a target $0\le k<n-1$ take
$$
 H=2+a_{n-1},\quad h=4H,\quad
 M=\text{least power of }b\text{ at least }100b^3nH,\quad
 Q_*=\text{least power of }b\text{ at least }100b^4 n^2 M^2 .
$$
Use disjoint blocks of capacity $Q_*$ in the upper half of the $w$ digits. In one block let $u,v,c_i$ be the corresponding digits of $U',V,D_i$ and write $p_i=c_i+u+a_i v$. Incoming carries are in $[0,H]$. Use the four choices obtained by adding $0,h,M,M+h$ to $u$, leaving $v$ fixed. Require
$$
 \begin{aligned}
 u+M+h&<Q_*,\quad p_i\bmod Q_*<Q_*-H-M-h &&(0\le i\le k),\\
 p_k\bmod b^2M&\in[DM-h,DM-H),\\
 p_i\bmod M&<M-h-H &&(0\le i<k).
 \end{aligned}
$$
For uniform $u,v$ the target condition has probability $(h-H)/(b^2M)\gg_b1/n$. Conditional on a target residue, translation by $(-a_k,1)$ modulo $Q_*$ preserves it and changes $p_i$ by $a_i-a_k$ modulo $M$. Thus the relevant subgroup has index at most $H$ because the slopes are distinct. The earlier tests fail conditionally with union probability at most $n(h+2H)/M<1/4$. The first line costs $O(nM/Q_*)=o(1/n)$ unconditionally. Greedy packing retains disjoint foursomes with total probability $\gg_b1/n$, since each point belongs to at most four. No choice changes the outgoing carry at any tested index.

At earlier indices adding $h$ never crosses a multiple of $M$, so the alternating sum of the four block digit sums in order $+,-,-,+$ vanishes. At the target it crosses once. In units of $M$ the upper part changes from $D-1$ to $D$, or with the extra $M$ from $D$ to $b$. The low digits cancel, giving alternating sum $-D$ for every possible incoming carry.

Apply the finite Fourier argument of [TriangularDigits, Section 3](TriangularDigits.md) to $(H_0,\ldots,H_{k-1},H_k\bmod B)$ with modulus $T=40Dw+2$ on the full coordinates. After exposing which foursomes are hit and the nonselected digits, the hidden choices are independent with fixed incoming carries. Each nonzero final frequency gives contraction at most $\exp(-c/B^2)$ per hit by the alternating sum. There are $\gg_b w/\log(2n)$ available blocks. Fourier inversion gives total variation at most
$$
 T^k B\exp\left(-\frac{c_b w}{nB^2\log(2n)}\right)
$$
upon replacing the last residue by a fresh uniform value. Since $n\le w^{1/7}$ and $B<bn^2$, the error beats every inverse power of $w$. Project to the earlier residues and the next one, average over the exposed low digits and sum over $k$. All discarded probabilities in Sections 1–4 also beat every inverse power of $w$. This proves the asserted independence for (2), and the [coupling bound](LocalMeeting.md) gives (1). $\square$

The [integer checks](verify_uniform_windows.py) illustrate the simultaneous positive change and the distinct-slope calculation. They do not measure the rate in (1).

## 5. A smaller image at each sparse recording time

For a real $u\ge1$ put
$$
 \Lambda(u)=(1+\log(1+\log(1+u)))^{1/14}.
$$
The theorem gives a uniform bound on actual images, including intervals far above the origin. For every interval $I$ of $L$ nonnegative integers,
$$
 |T_d^n(I)|\ll_b L/\Lambda(L). \tag{6}
$$
Indeed, split $I$ into its progressions of step $m$. The number of distinct outputs on each is at most one plus the number of adjacent unequal outputs. Apply (1) with $g=m$ to bound their total. The estimate holds at every later common time by determinism. For the finitely many small lengths not covered by the time convention take zero extra steps and increase the constant.

In the notation of [SparseClocks](SparseClocks.md) this improves the bound to
$$
 \boxed{\displaystyle
 R_b(e;X)\ll_b \frac{H_X^{57D}\log(2+H_X)}{\Lambda(H_X)},
 \qquad H_X=1+\log(2+e+\log_b^*X).} \tag{7}
$$
The drift $e$ and cutoff $X\ge1$ are arbitrary. To prove (7) we use the recording times from Section 2 of that note. At scale $P=b^h$, drift $d=P-Dh-30D$ and time $N=bP$, there are $O_b(h^{57D-1}\log(2+h))$ different recording times $i\le N$. At each such $i$ every recorded position lies in an interval centered within one unit of $iP$ of length at most $C_b h$, by the bound on $r_i=iP-1-X_i$. The starts set aside at the beginning contribute another $O_b(h)$ outputs.

Take $L_h=\lceil C_b h\rceil+2$ with the constant sufficiently large. Enlarge each recording interval to this length within the nonnegative integers. Apply (6) to each at the **same** additional number of steps $n_h$ specified above for $L_h$. At time $N+n_h$ all paths recorded at time $i$ have advanced at least $n_h$ times since their record. Their image has size $O_b(h/\Lambda(h))$ even when $i=N$. Multiplying by the number of times and adding the starts set aside gives the bound in (7) with $h$ in place of $H_X$ for the local image. We use the later time explicitly because a path recorded at $N$ has no steps left in the original estimate.

The embedding in Section 3 of SparseClocks has room for the extension. Indeed $n_h=o(P)$, so from an entry at most $P+O_b(h)$ all $N+n_h$ steps stay below $b^{2h+2}$ by the first-crossing bound
$$
 P+O_b(h)+(bP+n_h)(d+D(2h+2))=(b+o(1))P^2<b^2P^2 .
$$
The same choice of $h$ there gives $h\asymp_b H_X$ and proves (7). This also improves the upper bound on the common rank in [CommonTransversals](CommonTransversals.md) and [TowerPartitions](TowerPartitions.md) by the factor $\Lambda(h)$, since their initial rank estimate uses the same child of width $b^{2h+2}$. The improved upper bound still grows with the scale.
