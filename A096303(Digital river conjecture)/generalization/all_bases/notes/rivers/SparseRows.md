# A common interval of rows with sparse displacements in every base

**Status.** Hand proof candidate. There is no lower cutoff on the radix. The starting height can depend on the fixed radix. The assertion is a simultaneous localization of the actual trajectories, with different centers allowed.

Fix any integer $b\ge2$, put $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and $T_d(x)=F(x)+d$. For a fixed integer $a$ use
$$
      P=b^h,\quad d=P-Dh-a,\quad
      k=\left\lfloor\sqrt{h/D}/10\right\rfloor,\quad
                  M=P/b^k,\qquad W=P b^{2k}.
$$
The local drift $d$ is positive at large $h$. At a row of index $t$ write the position as $X=(t+1)P-1-v$. The initial index is $\lfloor X_0/P\rfloor$. The convention for increasing the row index is given in Section 1.

**Theorem.** Fix $C>0$ and $A>0$. There are constants $c,c_0$ depending at most on $b,a,C,A$ such that the following holds for every sufficiently large integer $h$. Put $p=\lceil c\log h\rceil$. Form the integers $U$ with $p$ digits equal to one, all in places $2k,\ldots,10k-1$, and all other digits zero. For all but a fraction at most $h^{-A}$ of these choices, **simultaneously for every integer start** $0\le X_0\le CP$ at drift $d$, there is a $j=j(X_0,U)$ with
$$
       0\le j\le b^k,\qquad s(j)\le p+c_0                           \tag{1}
$$
such that for the entire interval of consecutive rows
$$
                 UP\le t< UP+W
$$
there is one position $X(t)$ on the trajectory per row, related by the actual updates, with
$$
         \boxed{\quad |(t+1)P-1-X(t)-jM|\le 6M .\quad}              \tag{2}
$$
Thus the error is $6b^{-k}$ of the nominal step $P$ and the duration is $b^{2k}$ times that step. The number of candidate centers is at most $\exp(O_{b,a,C,A}((\log h)^2))$, though the whole grid has $b^k+1$ points. The theorem includes all labels and phases.

For any fixed $0<\alpha<1/2$, one may instead take $M=P/b^{\lfloor h^\alpha\rfloor}$, replace $k$ in (1) by $\lfloor h^\alpha\rfloor$ and take $p$ **constant** depending also on $\alpha$. The clock positions, $k$ in $W$ and the probability bound are unchanged.

We use a spatial counterpart to [SparseClocks](SparseClocks.md). A large digit sum in a leading spatial word forces a crossing at the next light clock. Each such crossing can be charged to a specified sparse point. A reverse estimate prevents a second charge to that point before the next row repetition. Sampling many light clocks instead of powers alone pays for the number of distinct paths left by the initial compression.

## 1. The row rule and a bound on retreats

Until the end of the observations, on a nonnegative depth $0\le v<P$ compute
$$
                             z=F(v)+a-s(t).
$$
If $z\ge P$, keep the same row $t$ and use $v'=z-P$. Call this a hold. Otherwise use $v'=z$ at row $t+1$. On a negative depth use $y=-1-v$ and
$$
                      y'=F(y)+s(t+1)-Dh-a                          \tag{3}
$$
at row $t+1$. These are exactly $T_d$ by complementation of the low $h$ digits. A new sign or a hold starts with magnitude at most $C_1 h$ for a constant depending only on $b,a,C$. Consecutive holds are impossible for large $h$.

All clocks used below are at most $b^{h+10k}+P$. In (3) complement the clock in $h+10k+1$ digits. The resulting decreasing-clock coefficient is $D(10k+1)-a$. By [AnyStride, (9)](../comparison/AnyStride.md), on all negative portions $y<P^{0.8}$, as is verified below with a larger coefficient. This proves the chart by a first-failure argument.

Use $m=k$ or $m=\lfloor h^\alpha\rfloor$, so $m\le k$ eventually, and in both cases $M=b^{h-m}$. For every $Y=jM$ with $1\le j\le b^m$, if a trajectory has $v\ge Y-C_2 h$ for a fixed $C_2$ and no intervening hold, then at every later observation
$$
                            v\ge Y-P^{0.8}.                         \tag{4}
$$
This also holds at all intervening steps. In fact on $v=Y-1-w$, $0\le w<M$, with input below $P$, we have
$$
        w'=F(w)+s(t)-D(h-m)-s(j-1)-a .
$$
A crossing from above $Y$ starts with $w\le C_1 h$ after increasing $C_1$ if necessary. Complementing the clock as above gives an upper coefficient at most $D(11k+1)+|a|$. From a floor of order $h$, (9) of AnyStride bounds the logarithm to base $b$ of the peak by
$$
             \frac{(D(11k+1)+|a|)^2}{2D}+o_b(h)
                        \le (121/200)h+o_b(h)<0.8h .
$$
Here the parameters are fixed except for $h,k$. This upper bound is smaller than $M$ in height. In particular a path starting near $Y\ge M$ cannot even change to negative depth before a hold. This proves (4) and the estimate following (3).

## 2. How many paths and how many holds?

The number of different arrival states at row $P$ is bounded by a fixed polynomial in $h$. We consider the first state on arrival if a hold occurs there. Paths with neither a sign change nor a hold before this arrival are covered by [SpatialCompression](../comparison/SpatialCompression.md) at the fixed coefficient $a$, starting at one of the bounded initial rows. The other paths can be recorded just after their first such event as follows.

Mark all nonnegative clocks with digit sum at most
$$
                      p_0=\max(1,a+27D).
$$
In an open gap between consecutive marks, if $t_*$ is the left mark then $s(t)=p_0+s(t-t_*)$ as in SparseClocks, Section 2. From a fresh positive entry of size $O_b(h)$ every consecutive nonnegative run in this gap stays of size $O_b(h)$ by [ExplicitCeilings, Section 1](ExplicitCeilings.md) at upper coefficient $-27D$. In particular it cannot hold. On negative portions up to row $P$, (3) with the clock complemented in $h+1$ digits has fixed coefficient $D-a$, so [AnyStride, (2)](../comparison/AnyStride.md) gives size $O_b(h)$ as well. The implicit constants can also depend on $a,C$. Use the next mark at or after the new state or row $P$, whichever comes first. These rules bound the recorded state by $O_b(h)$ and give a polynomial number of choices, since there are at most $\binom{h+1+p_0}{p_0}$ marks up to $P$. A record includes the current row and state and therefore determines the continuation. This proves the polynomial bound even when the initial array spans several rows.

In the whole longer experiment each trajectory has at most a polynomial number of holds. Indeed between any successive two holds the closed clock interval must contain a mark. Otherwise on the open gap the fresh nonnegative portions stay of size $O_b(h)$ as just proved, even after a negative portion, since an output that changes sign has size $O_b(h)$. A mark is shared by at most two such intervals, and there are at most $\binom{h+10k+2+p_0}{p_0}$ marks. The number of paths after row $P$ times one plus the maximal number of holds per path is therefore at most $h^B$ for some fixed $B$. This bound is independent of the sampling weight $p$.

## 3. The charge at a sampled clock

Write $T=UP$ for a sampled clock. Consecutive samples are at least $W$ apart, all exceed $P$ and $T+W\le b^{h+10k}$. Split a path into intervals between holds. Within each such interval a sample is called close if on arrival its depth is within $2M$ of some point in
$$
 \mathcal G=\{jM:0\le j\le b^m,\ s(j)\le p+c_0\}.
$$
The endpoints zero and $P$ are included. We will discard any sample whose interval $[T,T+W)$ contains a hold, at most one sample per hold.

Fix an integer $A_0$ for the unit-stride lower comparison in [FastStride](../comparison/FastStride.md). At coefficient $A_0$ or higher a nonnegative start at clock zero gives a nonnegative continuation with lower bound $t-O_b(1+\log(2+t))$. Use $c_0=A_0+|a|+D+3$ with $A_0$ positive. Suppose a retained sample is not close. Its depth is nonnegative by Section 1 and $s(\lfloor v/M\rfloor)>p+c_0$. In the first $m$ digits of $v$ in $h$ places, take the shortest prefix $j'$ of digit sum at least $p+A_0+|a|$. With its length $q\le m$ write
$$
             V=b^{h-q},\qquad v=j'V+x,\quad 0\le x<V,
                              \qquad Y=(j'+1)V .
$$
Then $Y\in\mathcal G$ since $s(j'+1)\le s(j')+1$. Up to the first exit of the cell the excess at clock $T+i$ has the exact rule
$$
                    x'=F(x)+a+s(j')-p-s(i)\qquad(0\le i<V).
$$
Indeed $T$ is a multiple of $P$ of digit sum $p$. This is the only place in the proof requiring the particular sum at a sampled clock. The coefficient is at least $A_0$. The path reaches $Y$ within $V$ steps or comes within $O_b(h)$ below $Y$ at the end of these steps. It cannot exit on the lower side. This conclusion includes $Y=P$ when there is no hold.

At the sample the depth was below $Y-2M$. By (4), by the next sample in this hold-free interval and forever after within the interval the depth is above $Y-M$. Thus **each non-close sample charges a different member of $\mathcal G$**. The argument allows a mark between the samples. Only a hold ends the restriction imposed by (4).

## 4. Keeping one center for the whole interval

Within a hold-free interval use the running maximum $R(t)$ of $\lfloor v/M\rfloor$, starting just after the preceding hold or at the initial row. The estimates of Section 1 imply
$$
                  R(t)-1\le\lfloor v/M\rfloor\le R(t).
$$
For a positive maximum use (4) at its attainment. For a maximum of zero or $-1$ use the negative bound of Section 1. At close samples $R(T)$ is consequently within three of a grid index of $\mathcal G$, giving at most $7|\mathcal G|$ possible values. As the maximum is nondecreasing, at most $7|\mathcal G|$ close samples can have a strict increase of $R$ during $[T,T+W)$. Any later close sample starts strictly above that earlier value. At all other close samples the depth remains within $6M$ of the original center, proving (2) there. A sample on the row of a hold was already discarded. When merging identical arrival states at row $P$ one may restart the running maximum there.

Combining Sections 2–4, the number of discarded or unsuccessful choices for **any** of the initial states together is at most
$$
  10 h^B|\mathcal G|,\qquad
         |\mathcal G|\le 1+\binom{m+p+c_0}{p+c_0}.                 \tag{5}
$$
All later grid assignments can depend on the initial state. The successful clocks are common to them all.

## 5. Counting clocks and an actual placement

There are exactly $\binom{8k}{p}$ sampled clocks. When $m=k$ and $p=\lceil c\log h\rceil$, the ratio of the binomial in (5) to this count is at most
$$
           (2k)^{c_0}\left(\frac{2k}{7k}\right)^p
$$
for large $h$. Use $k+p+c_0\le2k$, $8k-p\ge7k$ and cancel the factorials. This proves the first version, for example with $c=10(A+B+c_0+1)$. For $m=\lfloor h^\alpha\rfloor$ and fixed $p$, the exceptional fraction is
$$
              O_{b,a,C,p}\left(h^{B+\alpha(p+c_0)-p/2}\right).
$$
Choose $p$ so that this exponent is below $-A$. This proves the second version.

Here is a geometric consequence for every fixed external drift $e\ge0$. Use the local theorem with $C=2$, put $Q=b^{2h+10k+2}$ and let $V$ be the repunit of length $d-e$. In the block starting at $Y=VQ$ with width $Q$ the ordinary iterations are translates of $T_d$. Every original start below $Y$ with positive shifted value enters the block at offset below $2P$ for large $h$. To check even jumps from far earlier positions, write the previous point as $vQ+u$, $v<V$, $0\le u<Q$. For $v=V-1$ use $s(V-1)=d-e-1$ and $s(u)\le D(2h+10k+2)$. For $v<V-1$ even the global step bound $e+D(d-e+2h+10k+2)$ is below $Q$. Thus the entrance assertion holds. All local observations fit in this block since the row index stays at most $b^{h+10k}$ and the negative side has size below $P$. In particular all earlier physical orbits admit the common observations (2) after translation by $Y$, allowing them to have used different step counts before the first chosen row.

For example on any subinterval of $n$ steps in (2) with $n\ge P/b^{m/2}$, the mean digit sum of the local offsets on the actual orbit differs from $Dh+a$ by at most $12 b^{-m/2}$. Sum the exact increments over this subinterval and use (2) at both endpoints. On the translated physical trajectory the mean digit sum instead differs from $P-e$ by at most the same amount.

## 6. Simultaneous smaller rows for finitely many trajectories

Fix $q\ge1$ of the trajectories, and use the first version. For any specified $g=o(k/\log h)$ with $g\to\infty$, all but $o(k)$ integers $l\in[k/4,3k/4]$ give the following simultaneously for all these paths on the entire interval (2). With $R=P/b^l$ there is a fixed integer $v_i\in[0,b^l]$ per path such that
$$
             |X_i(t)-((t+1)b^l-v_i)R|\le 3 R b^{-g} .             \tag{6}
$$
Indeed use $g$ rounded up. For each of the $q$ grid indices written in $k$ digits, exclude the at most $g(p+c_0)$ choices of $l$ putting a nonzero digit among digits $l+1$ through $l+g$, counted from the left. The index $b^k$ is already an exact multiple at every scale. Take $v_i=\lfloor j_i/b^{k-l}\rfloor$. Then $|j_i M-v_iR|\le R b^{-g}$, while $6M+1\le R b^{-g}$ eventually. This proves (6). The count works also for lists whose size times $g\log h$ is $o(k)$.

The choice $g=(1+\log h)^{6000}$ makes (6) narrower in relative terms than the windows in [TwoSidedRows](TwoSidedRows.md). There are two distinct constraints in applying those windows. The row indices in (6) advance by $b^l$, and the actual drift in force is still $P-Dh-a$. One cannot choose a new local multiplier at these internal observations without implementing that change by the digit sums on the **same** physical river. Also the phase corrections of two different centers need not agree. These are outstanding requirements for deducing a meeting. The [checks](verify_sparse_rows.py) cover the signed identities, the counting argument, and the smaller-row conversion.
