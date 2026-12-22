# Simultaneous meetings in intervals of linear width

Let $b\ge2$, $D=b-1$, $m$ the odd part of $D$, $s=s_b$, $F(x)=x+s(x)$ and $T_e(x)=F(x)+e$ for a fixed integer $e\ge0$. We use nonnegative integers with $x+e>0$. We construct large intervals at a prescribed spacing on a single physical river. All positions in all the intervals have a common final clock once their row numbers are taken into account.

The key choice is to make the negative-depth comparison have coefficient **at most** $-27D$. To force the first crossing from the positive side we complement at a smaller power. This gives a large positive coefficient in that comparison, without changing the drift.

## 1. Statement

Fix an integer $\kappa\ge28$. Implicit constants may depend on this choice. Write $P=b^r$ for a sufficiently large power and set
$$
 N=b^{r-\kappa},\qquad Q=NP,\qquad A=P-D(r-\kappa)+h,\qquad 0\le h<D .
$$
Thus $A$ can have any prescribed residue modulo $D$. Fix a nonnegative integer $S$. There are constants $c=c(b,S,\kappa)>0$ and $C=C(b,\kappa)>0$ such that the following holds. Put
$$
 H_-=\left\lfloor P b^{-C\sqrt{r\log(2+r)}}\right\rfloor .
$$
For $0\le i\le N/2$ take integer offsets $y$ by the following rules.

* At every such row with $i\ge1$ take $-H_-\le y<0$.
* Whenever $s(i)\le S$, also take $0\le y<cP$.

There is a single positive $Y$, with $Y+e\equiv A\bmod D$, and a single $n\le 2\lfloor P/4\rfloor^{1/4096}$ such that, writing $Z=Y+iP+y$, $Z'=Y+jP+y'$ for any two allowed points,
$$
 T_e^{N-i+n}(Z)=T_e^{N-j+n}(Z')
 \quad\Longleftrightarrow\quad
 2^{N-i}(i+y+A)\equiv 2^{N-j}(j+y'+A)\pmod m . \tag{1}
$$
In particular each matching pair in (1) gives an actual meeting with lag $j-i$, in the convention of [SingleTarget](SingleTarget.md). Strict increase makes the lag unique. Failure of the congruence excludes a meeting at that lag only.

The row $i=0$ alone gives equal-time coalescence by residue on a full interval of length at least $cP$. The maximum step size in the first block is $P+O_b(r)$. For any fixed number of consecutive rows one can choose $S$ to give this same linear scale on all of them. On the left, $H_-=P^{1-o(1)}$ works at every row up to $N/2$, independently of its digit sum. In particular (1) covers $P^{2-o(1)}$ distinct positions inside a block of length $Q$.

## 2. Two signed rules

First use local coordinates $X=iP+y$ in $[0,Q)$ at drift $A$. Advance the row by one per ordinary update. For $0\le y<P$,
$$
 y'=F(y)+s(i)-D(r-\kappa)+h=F(y)+h-s(N-1-i). \tag{2}
$$
For $-P\le y<0$ write $v=-1-y$ and put $v'=-1-y'$. The borrow in $iP-1-v$ gives
$$
 v'=F(v)-D\kappa-h-s(i-1). \tag{3}
$$
In both identities the input determines the formula, and the output may switch sides.

We first check that once either side is entered by a switch, all subsequent offsets are $O_b(r)$ and an early switch gives a nonnegative final offset at row $N$. A switch in either direction gives magnitude at most $H=3D(r+1)$ by (2) and (3). For consecutive negative inputs the [explicit ceiling](ExplicitCeilings.md) bounds the nonnegative depths by $3bH$. For consecutive nonnegative inputs the [reverse bound](../comparison/AnyStride.md) at fixed coefficient $h$ gives peak at most $2H$ for large $r$. There are only $D$ choices for $h$. These bounds justify both formulas up to the end by first crossing.

For the endpoint assertion suppose the first switch has occurred by row $N-r^2$. Throughout the last $r^2$ steps, (3) at a negative input gives a gain in the signed coordinate of at least $Dr-O_b(\log r)$, since $s(i-1)=D(r-\kappa)-s(N-i)$. An existing negative run must end. A new negative entry from (2) during these steps has depth $O_b(\log r)$ and returns on the next step. The last input, if nonnegative, gives $F(y)+h\ge0$ by (2). The final offset is therefore in $[0,2H]$.

## 3. Positive inputs of linear size

Let $A_0=A_0(b,1)$ be the increasing-clock constant of [AnyStride, Section 2](../comparison/AnyStride.md). Choose an integer $K\ge\kappa+3$ so large that
$$
 D(K-\kappa)-(D-1)-S\ge A_0,\qquad 2b^{-K}\le b^{-\kappa}/4.
$$
Take $R=b^{r-K}$ and $c=b^{-K}$. Starting with $0\le y_0<R$ on row $i$, set $w_t=R-1-y_t$. Until the first switch, as long as $0\le w_t<R$, (2) gives
$$
 \begin{aligned}
 w_{t+1}
 &=F(w_t)+D(K-\kappa)-h-s(i+t)\\
 &\ge F(w_t)+A_0-s(t).
 \end{aligned} \tag{4}
$$
Here we used $s(i+t)\le s(i)+s(t)$ and $s(i)\le S$. The cited lemma gives nonnegativity and $w_t\ge t-O_b(1+\log(2+t))$. In particular $w$ cannot become negative at the first failure of the chart. It must reach $R$ by time $2R$, which is exactly a switch to $y<0$. The switch occurs by row $3N/4$ and Section 2 applies.

The distinction between $P$ and $R$ is essential to (4). Complementation at $P$ would give the low coefficient of (3) even before the first switch.

## 4. Negative inputs at every row

Let $p=r-\lceil C_1\sqrt{r\log(2+r)}\rceil$ with $C_1$ large, and take the integers $n_p,N_p$ of [SquareRootReturn, Section 4](../comparison/SquareRootReturn.md) at stride one and coefficient $-27D$. They satisfy $n_p\le N_p\le r-\kappa-3$ for all large $r$ by the choice of $C_1$. Increase $C$ in $H_-$ so that $3bH_-<b^p$.

While a negative portion from the stated interval persists, (3) and the explicit ceiling keep $v$ below $b^p$. Take
$$
 T=(b^2-1)b^{r-\kappa-2}=N-N/b^2 .
$$
This is divisible by $b^{N_p}$. In the clock $t=i'-1$ of (3), the entire interval $[T-b^{n_p},T)$ occurs after the starting row and ends before row $N-r^2$. Indeed $T-b^{n_p}\ge N(1-b^{-2}-b^{-3})>N/2$. The return theorem precludes a trajectory staying in $[0,b^p)$ through that interval, including the last output. Thus a switch must occur by row $T+1$. Section 2 again applies.

Combining Sections 2–4, all indicated paths have **first** exit at $Q$ at exactly their assigned time $N-i$, with offsets in $[0,2H]$. Earlier positive offsets are strictly below $P$, and earlier negative offsets are above $-P$. This part concerns $T_A$ alone. It gives logarithmic width at the exit, before any use of a second block.

## 5. Joining the arrivals in one physical river

Take $J=\lfloor P/4\rfloor$ and choose $J\le d_*<2J$ with $d_*\equiv A+1\bmod D$ and time $n$ by [PowerDrift](PowerDrift.md). Let
$$
 \tau=(A+1-d_*)/D,\qquad
 V=(b^{d_*-e}-1)/D,\qquad U=Vb^\tau-1,\qquad Y=UQ .
$$
Both lengths are positive for large $r$. Then $s(U)+e=A$ and $s(U+1)+e=d_*$. Thus the actual drift $e$ realizes the two local maps $T_A,T_{d_*}$ successively. In the second block the initial offsets are at most $2H<J^{1/16384}$ eventually, and $2H+n(d_*+D(2r-\kappa))<Q$, so all necessary steps fit.

At the first exit write the offset as $z$. Doubling the shifted residue on each ordinary step gives
$$
 z+d_*\equiv 2^{N-i}(i+y+A)\pmod m .
$$
PowerDrift joins these offsets at the common additional time $n$ exactly for equal residues. This proves (1). $\square$

## 6. Consequences and the remaining gap

For any fixed integer $L\ge1$ choose $S\ge\max_{0\le i\le L}s(i)$. The same $(Y,n)$ realizes all lags from $1$ to $L$ between the initial interval and the following $L$ intervals. For each lag $j$, among the pairs $0\le y,y'<cP$, the condition is
$$
 j+y'+A\equiv 2^j(y+A)\pmod m .
$$
There are $c^2P^2/m+O_{b,L}(P)$ such pairs for each $j$. For arbitrary $1\le j<\lfloor N/2\rfloor$ the same conclusion with $H_-^2/m+O_b(H_-)$ pairs holds between the negative intervals of two rows separated by $j$, provided both rows are in $[1,N/2]$.

In particular this gives a bound on the time of a meeting for a positive fraction of all offsets in the first row. For those offsets the construction uses $N+o(P)$ steps. [PrescribedLag](PrescribedLag.md) handles a different placement in which the two intervals are adjacent at a carry and the smaller input takes fewer steps.

For a fixed label of period $\ell$, the right side of (1) partitions the allowed positions of that label into exactly $\ell$ groups for large $r$. A single representative per group remains to be joined **within this union of intervals**. More generally, for any initial point that visits the union, its group at a visit identifies a representative it meets. The number of groups is not an upper bound on the number of classes of arbitrary starts. A path can enter a row outside both intervals. Neither coverage of all incoming paths nor meeting between different groups follows here.

The [integer examples](verify_linear_windows.py) illustrate the signed rules and the clock labels at small scales, replacing $\kappa$ by small parameters. They do not test the large-scale constants or the asymptotic separation below.

## 7. How far the left interval can extend

There is a quantitative obstruction even at one row. Fix
$$
 0<\gamma<\sqrt{2/D},\qquad
 p=r-\lfloor\gamma\sqrt r\rfloor,\qquad B=b^p .
$$
For every $1\le i\le N/2$, the start $iP-B$ at local drift $A$ is **still below** $Q$ after $N-i$ steps. In particular the width of the left interval for the first-exit assertion of Section 4 cannot be increased to a fixed positive fraction of $P$. More generally put
$$
 L=D(\kappa-27),\qquad
 M=jB,\qquad 1\le j<b^{r-p-4},\qquad s(j)\le L .
$$
Starting at $iP-M$, the orbit stays at signed offset $-M+o(B)$ through row $N$, uniformly in these choices.

To see this, use $v$ in (3), initially $M-1$. Every nonnegative excess $z=v-M$ satisfies
$$
 z'\le F(z)-27D-s(i'-1)
$$
at row $i'$ by subadditivity and $s(M)=s(j)\le L$. Entry into the excess from below is at most $Dr$. Thus the explicit ceiling bounds the excess by $O_b(r)$. This estimate is used up to a possible first failure of $0\le v<P$.

On the other side set $w=M-1-v$. Whenever $0\le w<B$ the last $p$ digits are complemented, with high prefix $j-1$. This gives
$$
 w'=F(w)+D(r-p)+h-s(j-1)-s(N-i') . \tag{5}
$$
A new entry from negative $w$ has size at most $H=3D(r+1)$ by (3). The clocks $N-i'$ decrease by one. To bound a run in (5) take the excess over $H$. At nonnegative excess use subadditivity, and from $w\le H$ use $s(w)\le D(1+\lfloor\log_b H\rfloor)$. With
$$
 a=D(r-p)+h+D(1+\lfloor\log_b H\rfloor),
$$
the bound is $w\le H+R_a(1)$ by comparison with the reverse envelope of [AnyStride](../comparison/AnyStride.md). This includes the step crossing above $H$, since the envelope has floor one. Its logarithmic upper bound gives
$$
 \log_b R_a(1)\le (D\gamma^2/2+o(1))r .
$$
This is strictly below $p$ by a linear margin. Hence $w=o(B)$ and there can be no first failure of either chart. This proves the assertion, including $j=1$.

### Separate paths after the exit

Take only the $j$ given by sums of $L$ distinct powers from $1,b,\ldots,b^{r-p-5}$. There are $\binom{r-p-4}{L}\asymp_{b,\kappa,\gamma}r^{L/2}$ of them, and all starts at a fixed row have the same shifted residue modulo $m$. One step beyond row $N$ their first exit offsets are
$$
 P-M+o(B),
$$
since a step below $Q$ has size $P+O_b(r)$. The offsets are pairwise separated by at least $B/2$ and span less than $P/8$. Consequently they are separated by at least $B/2$ also modulo $d_*\ge\lfloor P/4\rfloor$, using distance to the nearest multiple of $d_*$.

For $\lfloor B/(32Dr)\rfloor$ further steps in the second block, a position relative to its first exit differs from an integer multiple of $d_*$ by at most $B/16$, since its digit sum there is at most $2Dr$. These steps fit by $B=o(P)$ and $Q=b^{-\kappa}P^2$. Thus no two of the listed paths meet during these segments, even with unequal times. They cannot have met in the first block either, since that would give equal first exits. At most one listed offset is within $B/8$ modulo $d_*$ of zero, so all the others also miss the small arrivals of Section 4 throughout the same number of further steps from each exit. These estimates are finite-time separations only. In particular they do not imply more than one permanent class on a label.
