# Counts at every integer between the two comparison coefficients

Let $b$ be sufficiently large and fix a nonzero physical label $\mathcal R$. Use $D=b-1=2^\alpha m$, $m$ odd, $F(x)=x+s_b(x)$ and $T_e(x)=F(x)+e$. Write $R_{\mathcal R}(e;X)$ for the number of meeting classes represented on the label by permitted starts at most $X$, with independent step counts allowed. Put
$$
                   H_X=1+\log(2+e+\log_b^* X) .
$$
We take $X\ge1$. Constants in the large-$X$ estimates may depend on the fixed base.

Use the stable lift of $-\mathcal R$ and the notation of [RecordRuns](../rivers/RecordRuns.md), with the enlarged allowance $J=J_*$ of [ExponentialGrid](../rivers/ExponentialGrid.md). In particular $a_0$ is the ordered upper threshold on the full lift. On its minimal rotation orbits $\mathcal P_r$, let $c_r$ be the first exact unit-speed coefficients of [FirstUnitCoefficient](FirstUnitCoefficient.md). With $C$ from [RaisedCoefficient](../rivers/RaisedCoefficient.md) put
$$
       v_r=C-c_r,\quad \Delta=C-a_0,\quad
       N=J-\Delta-3 .
$$
The cyclic indices are taken modulo $g$, the number of these orbits. Define
$$
                      v_*=\max_r\min_{0\le i<N}v_{r+i}. \tag{1}
$$

**Theorem.** Without an early exit hypothesis or a restriction on the integer gaps,
$$
        \boxed{\quad R_{\mathcal R}(e;X)\ll_b H_X^{\max(0,v_*-1)} .\quad} \tag{2}
$$
If $v_*=0$ there is one class by RecordRuns. If $v_*=1$ the whole label has a finite number of classes, uniformly in $e$. When $g\le N$ use $v_*=C-\max_r c_r$. The individual $c_r$ need not be known to obtain the unconditional estimate, summed over all labels,
$$
              R_b(e;X)\ll_b H_X^{\lfloor 2b\eta_b\rfloor},\qquad
 \eta_b=\exp\!\left(-\frac{(\log b)^{2/3}(\log\log b)^{1/3}}{30}\right). \tag{3}
$$
Indeed $v_*\le\Delta\le2b\eta_b+1$ and the zero label is a single class. This removes the logarithmic factor from the corresponding large-base estimate of [EarlyFilter](../rivers/EarlyFilter.md). The integer exponent in (3) still tends to infinity.

## 1. High records at each coefficient

Fix one orbit $\mathcal P_r$ of size $u$. Abbreviate $c=c_r$, $v=v_r$, $l=3(c-a_0)$. For $0\le k\le v$ take
$$
       x(t+1)=F(x(t))+c+k-s_b(t),\qquad
       x(t)-t+c+k-1\equiv 2^t p\pmod D,\quad p\in\mathcal P_r . \tag{4}
$$
We consider nonnegative paths and stop at a negative output. At size $B=b^n$ form $\mathcal H_{k,n}$ from all entries through clock $B$ at height at most $n^{12}$. Retain a first hit of $B$ by $B$ as its lead and overshoot, or a miss with $x(B)\ge JB/b$ as its deficit. Let $N_{k,n}=|\mathcal H_{k,n}|$.

We use three facts from the earlier proofs. They are uniform for this finite range of coefficients at fixed $b$.

* From height at most $JB/b$ on a cell of length $B$ the peak is at most $B+O_b(n)$. With a polynomial starting height, hits have bounded lead and overshoot. On successive cells of the larger interval ending at $bB$, the matched nonnegative excess over $iB$ in cell $i\ge1$ enters at height $O_b(n)$. See FirstUnitCoefficient, Section 1, using ExponentialGrid. We may use an initial height $(n+1)^{12}$ here.
* At $k=0$ and with the larger starting allowance $JB/b$, on a clock interval $[0,dB]$ for $2\le d\le b$ a terminal height above $(2+l)B+O_b(n)$ must come from the unique unit-speed record for its tag at $(dB,dB)$. More precisely the conclusion concerns either a hit by the deadline or a sufficiently high endpoint. Use the first-cell bound. After subtracting $B$ from both coordinates, the next cell starts with nonnegative excess $O_b(n)$ or receives it by a crossing. A record on this cell continues through the target by FirstUnitCoefficient. Without one, all later crossings of the second level are delayed and (5) of that note bounds the peak by $(2+l)B+O_b(n)$. In particular there are at most $u$ recorded terminal outcomes above the bound, including hits recorded at first attainment.
* For $k\ge1$ at any matched cut $jB$ with $2\le j\le b-1$, a first hit of $jB$ by its clock or a miss with $x(jB)\ge(j-1)B+JB/b$ gives a member of $\mathcal H_{k,n}$. Call this cut high. Otherwise call it low, including a start later than $jB$. To see the claim, remove $(j-1)B$ from time and state on the last nonnegative portion of the excess. Its entry is $O_b(n)$ and all input digits fit. No earlier interval could have reached $jB$. These arguments still hold if the original start is at height at most $JB/b$, since that is within the first-cell allowance and less than $B$.

As in [IntermediateCounts, Section 2](IntermediateCounts.md), whether a high cut is followed immediately by a low one is determined by its record, independently of $j$. In signed coordinates at this cut the transfer has $z'=z+\sigma_n(z)+c+k-\sigma_n(t)$ with $\sigma_n$ of [StableRecords](StableRecords.md). A high state's starting position is at least $JB/b$ above the preceding pivot or is a bounded overshoot above the current pivot. It can lose only $o_h(B)$ over this interval by the reverse estimate after complementation below $bB$. Thus the signed input stays above $-B$ until the next hit or deadline. In particular a recorded high-to-low transition cannot instead be high-to-high when used at a different regular cut of the same mesh.

## 2. Reducing the coefficient at a low cut

Use
$$
                         S_{k,n}=u+\sum_{i=1}^k N_{i,n}.
$$
Consider a comparison at $c+k$ starting anywhere by clock $dB$, of height at most $JB/b$. Use integer $d$ with $b-2J\le d\le b$. Count first hits of $dB$ by its own clock as pairs, and count actual terminal heights of misses if at least $JB$. The following argument allows $d$ and the required lower endpoint to decrease slightly during its application.

At a low cut of index $j=2$ or $3$, use local time $t-jB$ and subtract $(j-1)B$ from the state. On the last nonnegative portion in these coordinates the initial height is at most $JB/b$, using the low cut, a later crossing or a later start. The coefficient is precisely $c+k-1$ until the original upper target since the removed prefixes have weights differing by one. Its phase is in the same orbit. The remaining time is $(d-j)B$, and the new height needed to give a counted outcome has decreased by $(j-1)B$. By the successive upper cell bounds, the translated path stays at most at $(d-j)B+O_b(n)$, so cannot cause a first hit of the original target. We can allow a first hit of the translated target $(d-j)B$ instead. Such a hit pair determines the ordinary continuation through its deadline, since its clock and height are specified. All applications use the original equations up to the appropriate stopping time. The comparisons are actual equalities on each portion.

For $k>0$, at a high cut of index two the record alone determines the rest of the path. At a low cut of index two use the preceding reduction and repeat. There are at most $k$ reductions before reaching $c$, where the second fact of Section 1 applies. Even with one index three in place of two the final time is at least $(b-2J-2\Delta-1)B$ and the required endpoint is at least $(J-\Delta-1)B>(2+l)B+O_b(n)$ for large $n$. Thus at coefficient $c+k$ the count is at most $S_{k,n}$ and **a specified low cut at index two or three** accounts for at most $S_{k-1,n}$ outcomes. No multiplication of counts is needed, since the lower-coefficient terminal data determine an output at the higher coefficient by restoring the known shifts.

## 3. Charging a lost record over all exponents

Suppose $1\le k\le v$. At scale $n+1$ the high outcome test has threshold $JB$, with $d=b$. Its initial floor $(n+1)^{12}$ is below $JB/b$. Section 2 gives
$$
      N_{k,n+1}\le N_{k,n}+S_{k-1,n},\qquad
      N_{k,n}=O_b(n^k) . \tag{5}
$$
The second assertion follows by induction starting at $S_{0,n}=u$, summing the first inequality. Notice that the number of high misses at $k=0$ is not used in $S_{0,n}$.

Let $L_{k,n}$ count members of $\mathcal H_{k,n}$ which occur immediately before a low cut, at any index at least two on a path as in Section 2. The witness includes the next cut. Such a record cannot occur at index two in a path high at both indices two and three. Therefore
$$
       L_{k,n}\le N_{k,n}-N_{k,n+1}+2S_{k-1,n}. \tag{6}
$$
Indeed outcomes at height $n+1$ low at one of these indices cost at most the last term. The others are indexed by distinct available records at two, by determinism. In particular $\sum_{n\le H}L_{k,n}=O_b(H^k)$ by telescoping.

For $b-2J\le d\le b$, let $M_{k,n}(d)$ count the distinct endpoints in
$$
                              [JB,(d-J)B] \tag{7}
$$
of paths starting from at most $(n+1)^{12}$ and staying nonnegative and below $dB$ through its clock. We have
$$
           M_{k,n}(d)\le S_{k-1,n}+bL_{k,n},\qquad
           \sum_{n\le H} M_{k,n}(d)=O_b(H^k) . \tag{8}
$$
In fact an index-two low cut gives the first term. If it is high, there is a first later low cut. The cut at $d-J+2$ cannot be high, since that would give a position at least $(d-J+1)B$ followed by a drop of at least $B$, impossible by the complementary reverse bound. The final high record before the first low cut is counted by $L_{k,n}$. At each fixed index it determines the endpoint. There are at most $b$ choices of index. This proves (8).

The argument uses only one record for each final transition. When $k=1$, IntermediateCounts charges many consecutive records and gives a sharper dependence on $b$.

## 4. Applying the average to the original river

If $v_*=0$ use RecordRuns directly. Otherwise take $h=n+1$, $P=b^h$, $Q=B$ and let $a$ be within $D$ below $P/3$ in the residue class of $P+Dh-C$ modulo $D$. Put
$$
                              K=(P+Dh-C-a)/D .
$$
The natural exit test at $(a,K)$ is admissible for large $h$. Its inputs are below $P+Dh-C<2P$. The last $J-\Delta-1$ preceding blocks before $b^K$ have the required drifts $P-Dh-C-j$. The digit bound on earlier jumps brings every input to these blocks within the required allowance and with stable phase, as in [RankIntervals, Section 2](../rivers/RankIntervals.md).

Every acceptable path visits a point in the fixed rectangle of RaisedCoefficient, so these paths give at most a fixed number of first exits. Every remaining path has one repetition in each block from index $J-\Delta-1$ through index 3, and the rotation index advances by one. Thus by (1) at least one such block $j$ has $1\le v_r\le v_*$. A zero gap would already have made the path acceptable.

In that block subtract $jQ$ from the clock after its single repetition. The remaining coefficient is $C=c_r+v_r$ with normalized phase in $\mathcal P_r$. On the last nonnegative portion the initial height is $O_b(h)$, and the end at $(b-j)Q$ is intermediate by failure of the two entrance ranges. Specifically the endpoint is between $JQ$ and $(b-j-J)Q$ since the left allowance of RecordRuns exceeds $3JQ$. A prior attainment of $(b-j)Q$ would require a subsequent drop of at least $JQ$, excluded by complementation below $P$. Hence this endpoint is counted by (8) at $k=v_r$, $d=b-j$. The endpoint and the block determine the physical position, hence the first exit. Sum (8) over the fixed list of blocks and the eligible rotation orbits. In every interval $H\le n\le2H$ for sufficiently large $H$ we obtain **some** $n$ giving natural rank
$$
                                 O_b(H^{v_*-1}). \tag{9}
$$

To cover all original starts up to $X$ at drift $e$, let $M_j$ and $J_0(X)$ be as in [SparseClocks, Section 3](../rivers/SparseClocks.md). In particular $J_0(X)=\log_b^*X+O_b(1)$. Take $H$ large enough that $b^H/3-D\ge e+J_0(X)+1$ and all fixed cutoffs are met, with $H=O_b(H_X)$. The selected drift $a$ in (9) then satisfies $M_{a-e-1}\ge X$. By [ExitCertificate, Section 1](../rivers/ExitCertificate.md) the natural rank controls every original class represented up to $X$. This proves (2). $\square$

The [integer checks](verify_layer_counts.py) test the successive substitutions and count the losses in finite models. The exponents and all sufficiently large cutoffs in the proof are established by the preceding arguments, independently of these examples.
