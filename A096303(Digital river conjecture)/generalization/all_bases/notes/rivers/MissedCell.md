# From a finite loss of one cell to the exclusion of unit speed

**Status.** A hand proof candidate with a [finite calculation](verify_missed_cell.py). We give the argument for the cycle of 2 at base 127. It illustrates why a comparison can look persistent through several entire powers before the first loss becomes visible.

Write $b=127$, $D=b-1=126$, $m=63$, $s=s_b$, $F(x)=x+s(x)$. Take the following representatives on the negative stable lift modulo $D$ in doubling order,
$$
                      d=(2,4,8,16,32,64).
$$
Since $b\equiv1\bmod6$ there is just one rotation orbit. Consider nonnegative portions of
$$
        x(t+1)=F(x(t))+a-s(t),\qquad x(t)-t+a-1\equiv d_{p+t}\pmod D. \tag{1}
$$
We allow any starting clock and stop upon a negative output. Set
$$
             A=-2,\qquad C=-1,\qquad Q=b^3,\qquad J=b^6,\qquad H=16D .
$$

**Theorem.** On the physical label with the indicated negative lift, all permitted starts for $T_e(x)=F(x)+e$ meet, with unequal iteration counts allowed, for every fixed nonnegative integer $e$. The finite argument will show that at $a=A$ every fixed ordinary start remaining nonnegative has
$$
                       x(b^n)\le b^n/2
                       \quad\text{for all sufficiently large }n.    \tag{2}
$$
In particular the first unit-speed coefficient is $C$. We do not need to decide whether a slower unbounded trajectory exists at $A$.

## 1. Short words below the coefficient of interest

The following check uses the progression of (1) and $F^+$ from [ShortCarry](ShortCarry.md). On $[0,Q)$ at $a=A-1$, allow a new entry up to $H$ at each clock, taking the largest admissible value at the first clock. Before each update maximize with the fresh entry and update using $F^+$. In each of the six phases all nonnegative outputs are below $bQ$ and the last is at most $H-D$.

It follows that at every $a'\le A-1$ a word of length $Q$ from any entry of height at most $H$ has peak below $2bQ$ and ends at most at $H$ if present. In fact put $\eta=A-1-a'$. For $\eta<D$ translate the position down by $\eta$ and use $s(x+\eta)\le s(x)+\eta$ on nonnegative translated portions. The progression agrees, and after falling below zero the translated path cannot jump back above the fresh ceiling. The final upper bound is $H-D+\eta$. For $\eta\ge D$ use $F(x)\le H+D$ on $[0,H]$, by separating the last row of length $b$. The word conclusion holds on any aligned $Q$-interval after removing the time prefix. Thus at $A$ it also holds from any new entry up to $H$ at a clock at least $Q$.

For use below, at every $a'\le A-1$ an entry of arbitrary size at most $X$ has peak at most $2b^{m(X)}$, where
$$
 m(X)=
 \begin{cases}
   6,&X\le b^6/4,\\
   \max(16,1+\lceil\log_b(2X)\rceil),&X>b^6/4 .
 \end{cases}                                                        \tag{3}
$$
Indeed in the small case no crossing of the pivot $b^6$ is possible before clock $Q$, by the bound $X+6DQ<b^6$. Each later crossing gives excess at most $6D$. The nonzero time prefix in units of $Q$ pays for the spatial digit, so the excess remains below $2bQ$ until the end of the path. The larger case is the pivot induction of ShortCarry, Section 1, which now starts with this same $2b^6$ bound. In particular $c_0\ge A$ for the first coefficient without a linear bound on exact peaks.

## 2. The exceptional early starts

We claim that from an entry up to $H$ at any clock through $b^7$, at coefficient $A$, the entire peak through $b^7$ is less than $7J$.

For clock-zero to clock $Q-1$ use the early image test of [OrbitWindows](OrbitWindows.md) with ceiling $H$ both initially and on restarts. For the first $15b^2$ clocks take the exact image of every entry and continue these values separately. Bound entries from the later clocks by one maximum on the progression, updated by $F^+$. At each clock after it has been introduced, this maximum covers all smaller outputs on the progression. Require all outputs in this first word to be less than $bQ$. The bound for later entries has returned to at most $H$ at clock $Q$. Exactly one value per phase remains above it.

| Initial phase index | Remaining $x(Q)$ | $j$ below |
|---:|---:|---:|
| 0 | 2029868 | 4 |
| 1 | 2028234 | 3 |
| 2 | 2030006 | 2 |
| 3 | 2030022 | 1 |
| 4 | 2028542 | 6 |
| 5 | 2028354 | 5 |

The [integer computation](missed_cell.c) gives for these six values
$$
                         x(jJ+Q)=jJ+68 .                            \tag{4}
$$
Only 42 different cell computations are needed. To see this write $t=qQ+i$, $0\le i<Q$ and use $y=x-qQ$. With $l=\nu_b(q)$ and $r=\nu_b(q+1)$, an input with $-Q\le y<2Q$ has
$$
 s(x)-s(q)=
 \begin{cases}
       (3+l)D-1-s(-1-y)&y<0,\\
       s(y)&0\le y<Q,\\
       1-rD+s(y-Q)&Q\le y<2Q .
 \end{cases}                                                        \tag{5}
$$
Thus the $Q$ steps, with clock costs $s(i)$ and coefficient $A$, depend only on $l,r$ and the initial $y$. At the end subtract $Q$ to express the result at the next origin. The calculation starts at $q=1$, checks the chart at every input and checks $y<2Q$ also on output, reusing a value only for an identical triple. Every used $q$ is at most $6Q$. Hence all positions up to (4) are below $7J$.

For the rest of the clock through $b^7$, bound the excess over the fixed pivot $jJ$. At clock $jJ+Q$ the excess is below $H$. Every later crossing from below gives excess at most $6D+A-2$ since the time digit sum is at least $j$. On all remaining inputs the high clock prefix in units of $Q$ has digit sum at least $j+1$. Indeed before $(j+1)J$ the suffix in these units is nonzero, and thereafter the leading digit is at least $j+1$. The spatial prefix pays just $j$ up to excess $J$. Section 1 therefore gives a peak of the excess below $2bQ<J$. This also proves the claim for arbitrary later entries, by the last sentence of the second paragraph of Section 1.

## 3. An induction with a growing entry height

For $n\ge7$ put $P=b^n$ and $H_n=\max(H,nD)$. At $a=A$ we prove the following two conclusions from **any** starting clock in $[0,P]$ and height at most $H_n$.

* The trajectory does not hit $P$ by clock $P$.
* If present at $P$, it has height at most $P/2$.

At $n=7$ both follow from Section 2. We need two estimates for the induction.

**An initial time interval.** Set $R=P/b$ and $S=P/b^2$. Even from height $H_{n+1}$ there is no hit of $P$ by clock $R+S$. For this use [OrderedCharge](../comparison/OrderedCharge.md) with parameters $p_0=33$, $M_0=2$, $r=126/127$, $L=\sum_{i=0}^{D}r^i$ and $E=5/b+24/b^2$. The checked potential starts at most at $L^{n-3}$ because $\lfloor H_{n+1}/b\rfloor+M_0\le b^{n-3}$. On reaching $P$ its value would exceed $(1-E)L^{n-1}$. The clock weight up to the proposed hit is bounded by $L^{n-1}+rL^{n-2}$, by the first digit on the extra interval of length $S$. The step bound (5) of OrderedCharge and the strict inequality
$$
             L^{-2}+r^{p_0-A}(1+r/L)<1-E                           \tag{6}
$$
exclude the hit.

**A delayed excess.** Use the power
$$
 T=\begin{cases}
       Q&7\le n\le15,\\
       b^{2m(nD)+1}&n\ge16 .
    \end{cases}
$$
Then $T\mid S$ and
$$
                  (n+1)D T<P/2 .                                  \tag{7}
$$
For the first case check at seven. For $n\ge16$ with $nD\le b^6/4$ check at 16, where $T=b^{13}$. In either range the ratio decreases. In the remaining case $n>50$ and $T\le\max(b^{33},4b^5(nD)^2)$. The bounds follow already at 50 for this majorant and then by the ratio of successive terms. These comparisons give $T\le S$ as well.

On a succession of aligned clock blocks of length $T$ consider nonnegative excesses above a fixed pivot. Suppose each new crossing supplies height at most $nD$ and the coefficient after removing the prefixes in each block is at most $A-1$, up to a first excess $P$. Then the excess stays below $P$ and ends at most at $H_n$ at every block endpoint, provided it starts fresh or at most at $H_n$ at the first cut. For $n\le15$ this follows from the $Q$-word. For larger $n$ take $m'=m(nD)$. By (3) the peak in one block is at most $2b^{m'}<P$. On the last $2b^{m'}$ inputs the clock cost is at least $(m'+1)D-1$, whereas the excess digit sum is at most $m'D+1$. This gives a decrease of at least one per step until a new crossing or loss of the excess, restoring the required ceiling. The estimates allow any number of re-entries.

**Induction step.** Consider an entry up to $H_{n+1}$ in $[0,bP]$. First work up to $P$. A crossing of $P$ occurs only after $R+S$. From then through the input at $P-1$ every clock prefix in units of $T$ has digit sum at least two. Indeed in the first two leading digits we have either a leading one followed by a positive digit or a leading digit at least two. On a nonnegative excess above $P$ the spatial prefix contributes just one, and a fresh crossing supplies height at most $nD$. The delayed estimate therefore prevents a hit of $2P$ and gives $x(P)\le P+H_n$ whenever present.

In $[P,2P]$ subtract $P$ in both time and position on each nonnegative excess above $P$. This gives coefficient $A$ exactly until a first attainment of $2P$. The inherited height and every fresh entry satisfy the hypothesis at order $n$. Hence the attainment is impossible, and $x(2P)\le3P/2$ whenever present. An original entry later than $P$ is below the pivot and needs a fresh crossing.

Finally a crossing of $2P$ requires a delay of at least $T$ from $2P$ by (7), since each gain below $2P$ is at most $(n+1)D$. A later original entry needs at least this delay as well. For the inputs from $2P+T$ through $bP-1$ the clock prefix in units of $T$ has digit sum at least three. The spatial prefix at $2P$ contributes two. Each crossing from below gives height at most $nD$, using $s(x)\le1+nD$ below $2P$. The delayed estimate prevents an excess $P$, giving a peak below $3P<bP/2$ on this part. All translations rotate within the full group. This completes the induction. Since $H_n\to\infty$, (2) follows for each fixed ordinary start.

## 4. Consequence for the physical label

The [clock tests](orbit_words.c) of [OrbitWindows](OrbitWindows.md) with code 421 give the common early condition at $C=-1$. Its reverse graph has block size $b^2$. The ordered potential of Section 3 gives $g_0\ge28$ for the first coefficient of speed $b$. Thus
$$
             -2\le c_0\le -1,\qquad \Delta=C-c_0\le1 .
$$
Apply [UnitWeights](../comparison/UnitWeights.md) with $N=1$, $W_0=3$, $z=9/10$. Indeed $L_z z^{28-C}<1$, $z^{-3}+z^b<1+z^3$, and $c_0+D-1\ge\lceil b/2\rceil+8$. The common early condition supplies the required nonnegative portions from fixed large starts. There is a first unit line at some $a_0\in[c_0,C]$, attained by an infinite path. Equation (2) excludes $a_0=A$, so $a_0=C$. The only rotation orbit cannot supply a failure row in Section 4 of UnitWeights. This proves the theorem. $\square$

Run `python -B verify_missed_cell.py` here to check the finite words, the ordered potential, (6), the reverse graph and the common early condition. The large powers in the induction do not have to be generated.
