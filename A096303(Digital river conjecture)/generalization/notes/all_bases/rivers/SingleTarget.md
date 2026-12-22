# A single target phase and an uninterrupted ordinary trajectory

Fix $b\ge2$, $D=b-1$, $m$ the odd part of $D$, $s=s_b$ and $F(x)=x+s(x)$. Let $T_e(x)=F(x)+e$, with nonnegative integer drift $e$. The label of a permitted start is the doubling cycle of $x+e\bmod m$. Use the notation of [SparseControl](SparseControl.md):
$$
 a=Du,\quad p=a+27D,\quad P=b^r,\quad A=P-Dr-a,\quad
 N=b^{r+u},\quad Q=NP,\quad H=2D(r+u+3)+2a,\quad B=3bH .
$$
The integer $u$ is sufficiently large and fixed for the base, and $r$ tends to infinity. Use the same $Y,d_*$ and actual blocks with local drifts $A$ and $d_*$ as in Section 2 of that note.

The substitutions in [SparseControl](SparseControl.md) cannot all preserve the first exit at $Q$ for a label of period $\ell>1$. From a single start, two controlled continuations with one step of difference would have to give the same first exit in two different phases. Section 4 of SparseControl explains this obstruction. We restrict the test to **one** phase. Section 6 reduces it to one pair per surviving candidate. If all these pairs meet, the greatest common divisor of their time differences is exactly the period of the label.

## 1. Restricting the tests

Fix a label $\mathcal R$ of period $\ell$ and a target $\xi\in\mathcal R$. In assigned row $i$ define the predicted phase of a position $X$ by
$$
 \chi(i,X)=2^{N-i}(X+A)\bmod m .
$$
The prediction is unchanged under an ordinary step with a unit row advance. It is also unchanged by any substitution in the same row that preserves the shifted phase. At row $N$ it gives the shifted phase of the arrival at the second block, because $Q+A\equiv d_*\bmod m$.

In (5) of SparseControl it suffices to test the inputs with
$$
 \chi(i,iP-1-v)=\xi .
$$
Indeed for each initial offset $X_0<2P$ of this label choose the unique $j\in[2,\ell+1]$ with $2^{N+j-2}(X_0+A)\equiv\xi\bmod m$. At the first hit in Section 1 there, $i=t+2-j$, so $\chi(i,X_t)=\xi$. No subsequent step tests another prediction. Thus the same proof works if the equalities hold for just this target. They can be checked using actual first exits at $Y+2Q$, or more restrictively using first exits at $Q$ in the local coordinates. In the latter case color a position beyond $Q$ by itself. This still transfers color equality to the actual second block. There is no assertion that the restricted tests pass.

## 2. What a counterexample forces

Put
$$
 M=\lfloor P^{1/32768}\rfloor,\qquad V=\lfloor P/4\rfloor,\qquad L=\lfloor\epsilon_b P\rfloor .
$$
Here $\epsilon_b>0$ is a sufficiently small constant fixed below. Suppose that at drift $e$ two fixed starts of label $\mathcal R$ never meet. Then for **every** sufficiently large $r$ and **every** $\xi\in\mathcal R$, there exist $q\ge0$ with $s(q)\le p$ and $0\le v_0\le B$ with the following properties.

1. Put $i=q+1$. The initial prediction is
$$
 \chi(i,iP-1-v_0)=2^{N-i}(q+1-v_0)\equiv\xi\pmod m .
 \tag{1}
$$
Indeed $A\equiv1\bmod m$. We have $i+L<N$.
2. For $0\le j\le L$ the **ordinary** positions at drift $A$ are
$$
 X_j=(i+j)P-1-v_j,\qquad
 v_{j+1}=F(v_j)+a-s(q+j),\qquad 0\le v_j<V .
 \tag{2}
$$
The recurrence is used for $j<L$. There are no corrections in this segment.
3. For every $0\le j\le L$ and every $0\le y\le M$ with $y\equiv-1-v_j\bmod m$, the two points
$$
 Y+X_j,\qquad Y+(i+j)P+y \tag{3}
$$
never meet at the fixed drift $e$. In particular the corresponding local inputs have different first exits at $Q$ under $T_A$.

These requirements concern one continuous orbit segment and many alternative starts at its successive rows. They require disjointness even at unequal times. Section 4 explains why this last distinction is essential.

**Proof.** Color by actual meeting classes at drift $e$. All points $Y+Q+y$ with $0\le y\le 2M$ and $y+d_*\equiv\xi\bmod m$ have one color by [PowerDrift](PowerDrift.md), since $2M<\lfloor P/4\rfloor^{1/16384}$ eventually and the extra steps fit. Choose one of the two original starts whose color differs from this one. Enter the first block and make the first hit for the $j$ selected in Section 1. From now on use the assigned rows. The initial negative depth is below $Dr+a$ in the coordinate $v$.

At each negative input $i'P-1-v$ with $0\le v<V$, first look for a position $i'P+y$, $0\le y\le M$, $y\equiv-1-v\bmod m$, of the same actual color (adding $Y$ to both positions). If possible, replace the input by that position **at the same time**, then take the ordinary step. Otherwise take the ordinary step without replacement. At nonnegative offsets simply take the ordinary step. This is a mathematical construction using the equivalence relation, with no claim of an algorithm for deciding it. It preserves color and the prediction. Stop on reaching a negative depth $v\ge V$ or row $N$, whichever comes first.

Every nonnegative portion has peak at most $2M$. It begins at height at most $M$ or at a sign change of size $O_b(r)$, and the reverse ceiling of [AnyStride](../comparison/AnyStride.md) applies to (3) of SparseControl. Every new negative entry has depth at most $H$ by the same formula. Until the stopping test, all offsets are within the signed charts. The step reaching the depth threshold cannot overshoot by more than $Dr+a$.

If there is no hit of the threshold, the last input cannot produce a nonnegative offset at row $N$, since that offset would be at most $2M$ and of the target color. Thus there is either a hit or a negative endpoint.

Consider the last uninterrupted run of ordinary negative inputs leading to this outcome, starting at depth at most $H$ after a sign change, a substituted input or the first hit of Section 1. It must include a marked input. Otherwise the open-gap estimate of SparseControl gives depth at most $B$ throughout, excluding a threshold hit. If such a run reaches the end, it cannot last $r^2$ final steps since a negative input gains at least $Dr-O_b(\log r)$ there. An entry from a nonnegative offset during those last steps has depth $O_b(\log r)$ by the reverse rule and returns on the next step. The final nonnegative update has zero reverse cost. Thus a negative endpoint in this case is impossible as well.

Let $i$ be the first marked input on the run. The depth $v_0$ there is at most $B$ by the open-gap bound, including the output of the step before the mark. Write $g=\lfloor p/D\rfloor+1$. The last $b^{r+u-g}$ integers below $N$ have at least $g$ maximal digits, so $N-i\ge b^{r+u-g}$. By [LinearComparison, Section 1](../comparison/LinearComparison.md), after $j$ further ordinary updates in this negative run the depth is at most $C_b(B+(1+a)j)$, including a first threshold hit. Choose $\epsilon_b$ with $2\epsilon_b<b^{u-g}$ and $2C_b(1+a)\epsilon_b<1/4$. Neither stopping event is possible within $L+1$ updates of row $i$ for large $r$. This proves (1) and (2). At each of these inputs the absence of a substitution gives (3). Equal local exits would give a common actual visit even if the exiting step left the block. $\square$

## 3. A compressed test on ordinary signed trajectories

Fix an integer $C\ge1$, put $T=r^C$, and use only the first $T$ steps of (2). The test below is a necessary condition for a counterexample. The number of different clock descriptions is polynomial in $\log r$.

Let $g=\lfloor p/D\rfloor+1$ and $k=g+\lceil\log_b(T+2)\rceil$. Write $q=c b^k+w$, $0\le w<b^k$. Since $s(w)\le p$, the top $g$ digits of the $k$-place string for $w$ cannot all be maximal. Hence $w+T+1<b^k$. Write $h_0=s(c)$. The two clock costs needed through these steps are exactly
$$
 s(q+j)=h_0+s(w+j),\qquad s(q+j+1)=h_0+s(w+j+1). \tag{4}
$$
For (1) also keep $q\bmod\ell$. Thus it suffices to enumerate
$$
 0\le w<b^k,\quad 0\le h_0\le p-s(w),\quad 0\le q_\ell<\ell,\quad 0\le v_0\le B .
$$
One may overcount impossible combinations. In (1) compute the base $q+1-v_0$ modulo $m$ using $h_0+s(w)+1-v_0$ and the exponent modulo $\ell$ using $N-1-q_\ell$. There are at most $\binom{k+p}{p}$ choices of $w$ by distributing digit units. This gives $O_b(r(1+\log r)^p)$ initial cases for fixed $C$.

Here is one exact rejection rule, requiring only ordinary signed updates. Use all offsets from zero to $M_0=r^C$, which is at most $M$ for large $r$. For an initial signed value $y$ on row $i+j$ the next value is
$$
 G_j(y)=\begin{cases}
 F(y)+h_0+s(w+j+1)-Dr-a,&y\ge0,\\
 y+h_0+s(w+j)-s(-1-y)-a,&y<0 .
 \end{cases} \tag{5}
$$
All positions used in $T$ steps from $[-1-B,M_0]$ have magnitude $O_{b,C}(r^{C+1})$ in this chart. Indeed before a first failure each update changes the signed value by $O_b(r)$ by the digit bounds below $P$, and the resulting sum is $o(P)$.

Starting with $E_0=[0,M_0]$ form $E_{j+1}=G_j(E_j)\cup[0,M_0]$ in the integers. Thus $E_T$ is the set of terminal signed values attainable by injecting a nonnegative offset at any one of these rows. For each negative candidate discard it if its path ever becomes nonnegative or if its final signed value belongs to $E_T$. Membership gives an actual meeting from one of the nonnegative starts at its injection time. The congruence in (3) is automatic by canceling the common number of doublings modulo $m$. The two positions being compared at the injection time have the same row. It follows that a counterexample requires a surviving candidate at **every** target on every sufficiently large scale.

One short rejection is particularly simple. At depth $v_j$ let $i'=i+j$. An equality on the very next step holds if
$$
 F(y)=Dr+D\nu_b(i')-2-F(v_j),\qquad 0\le y\le M_0 . \tag{6}
$$
Here $\nu_b(i')$ is the number of trailing zero digits of $i'$ in base $b$. Comparing the two images at the carry $i'P$ gives (6), since $s(i')-s(i'-1)=1-D\nu_b(i')$. Thus (4) also determines this quantity for composite bases.

The sets in this procedure have size $O_{b,C}(r^{C+1})$. Thus a direct implementation takes a polynomial number of elementary operations in $r$ for fixed $b,u,C$, including every initial case. It can retain only the current sets and the current candidate values. This count is for the truncated test. A surviving candidate might still meet later or come from an impossible clock. In fact the test cannot be emptied by synchronous comparisons alone, as the next section shows.

## 4. A necessary distinction between equal and unequal times

**The synchronous version of Section 2 holds unconditionally.** For every label, every target and every sufficiently large $r$, (1) and (2) hold for a segment where the pairs (3) never meet at equal times. For this assertion choose the same $Y$ as in Section 2 at any fixed drift $e$. The claim about distinct first exits is **not** part of this synchronous version.

For the proof, allow the first-hit choice $2\le j\le2\ell+1$. The same proof applies with $2\ell$ in place of $\ell$ in the shift of the comparison clock. Indeed the two small costs after that shift are at most $2D$ each, since their arguments are at most $2D+1$. The initial costs are bounded the same way. Take $u$ sufficiently large for the doubled time margin. There are now two choices $j,j+\ell$ predicting the same target from the same start $X_0$.

Use the following equivalence on positions with assigned row numbers. Positions $(Z,i)$ and $(Z',i')$ are equivalent if for some $n\ge\max(i,i')$,
$$
 T_e^{n-i}(Z)=T_e^{n-i'}(Z').
$$
This is an equivalence relation by persistence of a meeting. Every ordinary update with a unit row advance preserves it. At row $N$ the desired terminal offsets between 0 and $2M$ all give one such class by the equal-time conclusion of PowerDrift. At the common initial position $Y+X_0$ assign row $2-j$ or $2-j-\ell$. These are distinct classes since the orbit is strictly increasing. At least one is different from the terminal class. Starting with that choice, apply Section 2 with this equivalence in place of the ordinary colors. The initial row may be negative, which simply specifies the two time counts in the definition. The first hit has positive row number. Thereafter every proposed substitution compares two positions at the same row, so failure of a substitution means no equal-time meeting. This proves the assertion.

In particular the compressed test of Section 3 has at least one survivor for each target at every sufficiently large $r$. Its role is to identify candidates for the **unequal-time** question. A strategy relying on eliminating all of them by bounded synchronous computations would fail even if the conjecture is true.

## 5. An actual lag forced by corrections

Here is a complementary necessary condition **if the conjecture holds**. For two meeting positions define
$$
 \lambda(X,X')=s-t \quad\text{where}\quad T_e^s(X)=T_e^t(X').
$$
The lag is well-defined since the paths strictly increase. If the first path takes another $h$ steps to a second common point, the other path must take the same $h$ steps. It is additive on composable pairs by advancing the common points far enough. In particular one ordinary forward step has lag 1, and two positions of the same phase that meet have lag divisible by $\ell$.

For the same two choices $j,j+\ell$ as above, now take the original controlled paths of SparseControl, using the least nonnegative residue in its correction rule. Each update consists of an ordinary step, possibly followed by a substitution from the ordinary result to the chosen corrected result. Add $Y$ to all the local positions. If the conjecture holds on this label at $e$, all substitutions have a lag and that lag is a multiple of $\ell$. Let $L_j,L_{j+\ell}$ denote the two sums of substitution lags. The terminal positions have lag zero by PowerDrift. Comparing the two paths from the common start gives
$$
 N+j-2+L_j=N+j+\ell-2+L_{j+\ell},
 \qquad L_j-L_{j+\ell}=\ell .
$$
Thus the correction lags in these two paths generate precisely $\ell\mathbb Z$. In particular at least one must be nonzero.

Such a nonzero lag cannot arise from a very short meeting. At the marked row both positions after the ordinary step and the proposed substitution are within $O_b(r)$ of the same multiple of $P$. The marker is at least $b^{r+u-g}$ rows from the end as in Section 2. From either point, for the first $c_b P$ ordinary steps, signed offsets relative to successive rows stay within $P/4$ for a sufficiently small constant $c_b>0$. Indeed each same-sign portion has initial magnitude $O_b(r)$, including at sign changes. Both updates obey [LinearComparison](../comparison/LinearComparison.md) in their respective nonnegative coordinates, on increasing or decreasing clocks, so the magnitudes through $t$ steps are $O_b(r+t)$. This validates the signed charts by first crossing. Distinct counts up to $c_bP$ lie in disjoint row intervals. Thus at least one count in any meeting of a nonzero-lag substitution exceeds $c_bP$. This lower bound explains the need for a genuinely long or asynchronous argument.

## 6. One pair per survivor suffices

The test below keeps a single target $\xi$ and uses ordinary, unmodified orbits. Fix $T=r^C$ as in Section 3. Use the **actual** marked indices $i=q+1$ and $0\le v_0\le B$ satisfying (1). Retain only the survivors of Section 3, with their actual indices. For each survivor choose **one** $0\le j\le T$ and **one** $0\le y\le M$ in the residue of (3). Make a list of the corresponding pairs (3). For instance, always take $j=1$ and the least nonnegative $y$. There are $O_b(r^{p+1})$ pairs, even though the test for retaining an index can be shared by many indices.

**Dichotomy.** For every sufficiently large $r$, either some listed pair never meets, or the lags of the listed pairs generate exactly $\ell\mathbb Z$. In the second case all permitted starts of the label at or below $Y$ meet. Consequently the conjecture for this label and drift is equivalent to all pairs meeting on an unbounded sequence of scales. One fixed target suffices. The choices of comparison points may vary between scales.

**Proof.** Section 2 applies as soon as the two disjoint starts lie at or below $Y$. Its segment must survive the test, and no choice of a listed pair on it can meet. This proves the conclusion about starts below the cut.

To prove the lag assertion, take any integer $d\ge2$. In Section 4 weaken the equivalence of assigned positions to
$$
 (Z,i)\sim_d(Z',i')
 \quad\Longleftrightarrow\quad
 \text{the points meet and }\lambda(Z,Z')\equiv i'-i\pmod{d\ell}.
$$
Additivity makes this an equivalence. Ordinary steps with unit row advance preserve it. The same initial point with the two assigned rows differing by $\ell$ still gives distinct classes. The terminal points at the target phase remain equivalent. Thus the argument of Section 4 produces a segment on which every pair (3) either fails to meet or has lag outside $d\ell\mathbb Z$. It survives the synchronous test because that test only discards a negative path by a sign change or by witnessing lag zero. All size requirements in this argument are independent of $d$.

If all listed pairs meet, their lags are multiples of $\ell$, and for each $d\ge2$ some lag is not divisible by $d\ell$. This proves the assertion about the generated subgroup, including that it is nonzero. The converse for the conjecture follows since $Y$ tends to infinity and all listed pairs have the prescribed label. $\square$

### Restricting to rising edges

With $j=1$ and the least $y$, the same dichotomy holds for a sublist of the rising edges in [SparseControl, Section 4](SparseControl.md), translated by $Y$. Here is a way to generate it without knowing any colors. Join the two local positions in each chosen pair by consecutive edges of spacing $m$. Include every rising edge on that chain. An edge with equal images has lag zero. For a falling edge at $w$ include the rising crossing from [RisingEdges, Section 1](RisingEdges.md), at drift $A$, and the neighboring edge if the crossing covers one extra edge and that neighbor is rising.

Indeed the crossing images are $(w,w+m)$, $(w-m,w+m)$ or $(w,w+2m)$. The extra edge cannot fall by the spacing of falls. If the included edges meet, the crossing images meet with the crossing lag, since both inputs take one ordinary step. Subtracting the extra lag if necessary proves meeting on the falling edge and gives its lag. Adding along the chain now gives the lag on the chosen pair. For the window bounds, the new depth at $j=1$ is at most $2B+a$, precisely the bound used in SparseControl. Thus all included edges belong to its list, including the crossings near $iP$. After removing duplicates the same polynomial bound holds. Every included edge has the chosen label, so all its defined lags are multiples of $\ell$. This proves the dichotomy for this sublist as well.

For either list with this choice of $j,y$, if all pairs meet, at least one of them requires more than $c_b P$ steps on one side by the final estimate of Section 5. This gives a lower bound even if the number of starting pairs is small. The dichotomy gives no upper bound on when an unequal-time meeting occurs.

The [finite examples](verify_single_target.py) check (4)–(6) against direct updates, compare the propagated sets with separate injections at each time, and compute the lags at the first exit from two consecutive blocks. They use small illustrative thresholds and $d_*=2$. In these examples every retained pair meets by that exit and the lag gcd agrees with the predicted period for every target. These calculations do not establish the meeting condition at unbounded scales.
