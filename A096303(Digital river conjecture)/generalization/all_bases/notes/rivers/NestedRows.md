# Refining the common rows past the return scale

**Status.** Hand proof candidate, for all integer bases $b\ge2$. The refinement is inside a single physical block, with the same drift and with all the earlier starts retained. It uses the no-retreat estimate of [SparseRows](SparseRows.md) on successive shorter clocks. Applying the estimate just once at the finest spatial resolution would not work.

Write $D=b-1$, $s=s_b$, $F(x)=x+s(x)$, $P=b^h$, $d=P-Dh-a$ at a fixed integer $a$. Use the row convention of SparseRows, writing the trajectory as $X(t)=(t+1)P-1-v(t)$. At a hold the same row has a second position. Neither a choice of phase nor a restriction on the label is required.

## 1. Common grids

Fix $C>0$ and $0<\epsilon<1/2$. For all sufficiently large $h$ take
$$
 \begin{gathered}
 k=\left\lfloor \sqrt{h/D}/10\right\rfloor,\qquad
 n=\left\lfloor\frac{\epsilon\log h}{8\log\log h}\right\rfloor,
 \qquad w=\lfloor k/n\rfloor,\\
 M_i=b^{h-ik},\qquad B_i=M_i b^{4k-iw}\quad (0\le i\le n),\\
 p_i=\lceil(\log h)^{3i}\rceil\quad(1\le i\le n),\qquad
 S_i=\sum_{j=1}^i p_j,\qquad S_0=0 .
 \end{gathered}                                                     \tag{1}
$$
In particular $B_{i-1}/B_i=b^{k+w}$, $S_n<h^\epsilon$ with room to spare, and $M_n=P^{1-o(1)}$. Independently at each stage choose $U_i$ uniformly from the words of $k+w$ digits with $p_i$ ones and the other digits zero. Use
$$
                  T_0=0,\qquad T_i=T_{i-1}+U_iB_i .
$$
The intervals $[T_i,T_i+B_i)$ are nested and $s(T_i)=S_i$.

**Theorem.** For every fixed $A>0$ the following holds with probability at least $1-h^{-A}$ for all sufficiently large $h$. It holds simultaneously for all starts $0\le X_0\le CP$ of $T_d$. There is no hold in $[T_1,T_1+B_1)$. For each trajectory there are integers $Y_0=0,Y_1,\ldots,Y_n$ and a constant $C_0$ independent of $h$ such that
$$
 \begin{gathered}
 0\le Y_i\le P,\qquad M_i\mid Y_i,\qquad s(Y_i)\le S_i+C_0,\qquad
           0\le Y_i-Y_{i-1}<M_{i-1}\quad(i\ge2),\\
 \boxed{\qquad
           -P^{0.8}\le v(t)-Y_i<M_i
                    \quad (T_i\le t<T_i+B_i),\quad 1\le i\le n .
        \qquad}                                                     \tag{2}
$$
In particular the centers in (2) are successive prefixes of a **single** integer. The final center, except for the additional choice $P$, is specified by $nk$ digits with at most $h^\epsilon$ nonzero places. Its location error is at most $P b^{-nk}$ over at least $P b^{-nk+3k}$ consecutive input rows, where
$$
       nk\asymp_{b,\epsilon}\frac{\sqrt h\,\log h}{\log\log h},
              \qquad
       \frac{nk}{\sqrt{h\log\log(10+h)}}\longrightarrow\infty.       \tag{3}
$$
The latter denominator is the overhead in [AdaptivePrefixes](../comparison/AdaptivePrefixes.md). This comparison is for the absolute precision relative to $P$. The theorem does not assert a run of that many zero digits after the last nonzero place of $Y_n$.

## 2. A local bound within a parent interval

Suppose stages through $i-1$ have succeeded. At the first stage use the full initial experiment of SparseRows and discard a candidate child if it contains any hold of any trajectory. At the other stages there are already no holds. Within the parent write $t=T_{i-1}+u$, $0\le u<B_{i-1}$. Since the parent origin is a multiple of its width,
$$
                        s(t)=S_{i-1}+s(u).                         \tag{4}
$$
On the initial experiment the negative depths obey $v\ge-P^{0.8}$ throughout by SparseRows. This bound remains true on every subinterval.

Let $Y=jM_i$, $1\le j\le P/M_i$. From any occurrence of $v\ge Y-C_1h$ in the parent, up to a hold or the end of the parent,
$$
                              v\ge Y-P^{0.8} .                      \tag{5}
$$
Here $C_1$ can be any sufficiently large fixed constant, the same at all stages. In fact apply the complement identity of SparseRows to $Y-1-v$ using (4). The number of available low clock digits is exactly $\log_b B_{i-1}$. The upper coefficient on the resulting decreasing clock is at most
$$
        D\log_b(B_{i-1}/M_i)+S_{i-1}+|a|
                         \le 5Dk+o(\sqrt h).
$$
The entry on crossing below $Y$ from above has magnitude $O_{b,a}(h)$ by the one-step bound, since all clocks are below $B_0$. The logarithm to base $b$ of the peak from a floor of order $h$ is at most $h/8+o(h)$ by [AnyStride, (9)](../comparison/AnyStride.md). This proves (5), including validity of the chart because $P^{0.8}<M_n$. The calculation uses only five groups of $k$ digits of difference at one time. Using the whole initial clock with the last grid would have cost about $Dnk$.

## 3. The integer that has already been approached

For one path write $Y_*=Y_{i-1}$. On the parent $Y_*-P^{0.8}\le v<Y_*+M_{i-1}$ by induction. For $i=1$ the interval is used only from row $P$ onward, where $-P^{0.8}\le v<P$. Split at holds for this first step, using a new segment just after each hold. Define $R(t)$ to be the largest of $Y_*$ and the multiples $Y$ of $M_i$ in $[Y_*,Y_*+M_{i-1}]\cap[0,P]$ approached from the start of the segment through $t$, in the sense $v\ge Y-C_1h$ at least once. By (5) and the parent bounds,
$$
                  R(t)-P^{0.8}\le v(t)<R(t)+M_i-C_1h .                  \tag{6}
$$
For the upper inequality, the next multiple would otherwise already have been approached, or would exceed $P$. Inductively we use the slightly stronger upper bound $v<Y_*+M_{i-1}-C_1h$ from (6) at every stage after the first. This excludes the right boundary of the parent as a new center. At the first stage $P$ itself can be a center. If it is, all later centers on this trajectory remain equal to $P$.

Choose $A_0>0$ integral in [FastStride](../comparison/FastStride.md) for stride one, and put $C_0=A_0+|a|+2D+4$. Consider a candidate child with starting time $T=T_{i-1}+U_iB_i$ in this segment, having no hold in the child. If
$$
                            s(R(T))>S_i+C_0 ,
$$
the ordinary depth at $T$ is nonnegative and satisfies
$$
             s(\lfloor v(T)/M_i\rfloor)>S_i+C_0-1 .
$$
Indeed $R(T)>Y_*$ since $s(Y_*)\le S_{i-1}+C_0$. The floor is $R(T)/M_i$ or one less by (6), and decreasing a positive integer by one lowers its digit sum by at most one. Also $Y_*\le v(T)<Y_*+M_{i-1}$.

Read the prefix of $v(T)$ through the first digit at which its sum reaches $S_i+A_0+|a|$. This digit lies strictly after the parent prefix since $p_i>C_0$. If $V$ is the power at this place, write $v(T)=jV+x$, $0\le x<V$. We have $M_i\le V\le M_{i-1}$, and $Y=(j+1)V$ has $s(Y)\le S_i+C_0$. Since $T$ is a multiple of $B_i\ge b^{2k}M_{i-1}$, through the next $V$ inputs the calculation of [SparseRows, Section 3](SparseRows.md) applies with time prefix cost $S_i$. The excess in this cell has coefficient $a+s(j)-S_i\ge A_0$, so it reaches $Y$ or comes within $C_1h$ below $Y$ in these steps. Choose $C_1$ once by FastStride, using $\log_b V\le h$. The bound uses the fixed lower coefficient $A_0$ in the inequality.

Now $Y>R(T)$ because $Y>v(T)\ge R(T)-P^{0.8}$, both levels are multiples of $M_i$, and their digit sums differ. The stronger parent bound in (6) excludes an approach to $Y_*+M_{i-1}$ except at stage one, when $P$ is allowed. We have thus forced $R$ up to at least $Y$ by the end of this child. In the same segment no later child can charge this level again.

## 4. Counting the choices at each stage

In a given parent cell there are at most
$$
                 F_i=1+\binom{k+S_i+C_0}{S_i+C_0}
$$
possible levels of weight at most $S_i+C_0$. In fact the last $k$ new digits specify a candidate in the half-open cell. We also allow its right endpoint. Thus there are at most $F_i$ charges of Section 3. If $s(R(T))\le S_i+C_0$ and $R$ changes inside this child, discard that choice too. These changes discard at most $F_i$ further choices per segment by monotonicity. In any other child (6) gives the desired stronger version of (2) with $Y_i=R(T)$. The candidates are disjoint clock intervals since the spacing is a multiple of $B_i$.

By [SparseRows, Section 2](SparseRows.md) the number of paths from row $P$ times one plus their maximal number of holds is bounded by $h^B$ for a fixed $B$. This one polynomial pays for all the starts at every stage. All candidates at the first stage begin later than row $P$. The discarded fraction at stage $i$ given **any** already successful history is at most
$$
                    \frac{3 h^B F_i}{\binom{k+w}{p_i}}.             \tag{7}
$$
Here $w\ge k/(2n)$, $S_i+C_0+p_i\le w/2$ uniformly for large $h$ since $S_n=o(\sqrt h/\log h)$. On cancelling the factorials,
$$
      \frac{F_i}{\binom{k+w}{p_i}}
         \le 2(2k)^{S_{i-1}+C_0}
              \left(\frac{k+S_i+C_0}{k+w-p_i}\right)^{p_i}
         \le 2(2k)^{S_{i-1}+C_0}\exp(-p_i/(8n)).
$$
Since $p_i/(1+S_{i-1}+C_0)\gg_{b,a}(\log h)^3$ and $n\le\log h$, (7) is smaller than $h^{-A}/n$ for all large $h$. Summing proves the simultaneous assertion. The estimates in (3) now follow from (1). $\square$

## 5. Consequences for the physical orbits

Apply the placement of [SparseRows, Section 5](SparseRows.md) without any changes. Thus the result holds after a common translation at any actual external drift $e\ge0$ for every permitted start preceding that translation. Every interval is chosen before the individual start is specified.

For a useful integer formulation, choose any bounded number of these paths. There is a common integer $l$ with $nk/4\le l\le3nk/4$ such that, with $Q=P/b^l$ and $g=\lfloor nk/(10q h^\epsilon)\rfloor$ for $q$ chosen paths, each has an integer $u_i$ satisfying
$$
    \left|X_i(t)-((t+1)b^l-u_i)Q\right|\le 3Q b^{-g}
                    \qquad(T_n\le t<T_n+B_n).
$$
Use the zero-run count of SparseRows on the $nk$ digits of the centers. Here $g$ grows faster than every fixed power of $\log h$. Also on any two paths the difference of the centers is a sum of at most $2h^\epsilon$ signed powers of $b$, with repetitions allowed. These descriptions have no phase assumption. The dependence between the observed row indices and the available forward digit sums still has to be addressed before applying a meeting rule.

The [checks](verify_nested_rows.py) cover the translated prefix, the near-miss convention in (6), the loss count and the arithmetic of the nested clocks.
