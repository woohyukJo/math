# Consecutive heights that merge a whole early table

Use $b\ge4$, $D=b-1$, $m$ its odd part, $s=s_b$, $T_e(x)=x+s(x)+e$ with $e\ge0$ fixed. Fix an integer $A$, a nonzero doubling label $\mathcal R$ modulo $m$ and any finite list of pairs $(\tau,w)$ with
$$
             \tau\ge1,\quad w\ge0,\qquad
                  \zeta=1-A-\tau-w\bmod m\in\mathcal R.
$$
The data can include all pairs of the label in any fixed rectangle. All logarithms in growth estimates can be taken to base $b$.

**Theorem.** There are intervals of arbitrarily large consecutive integer heights $h$ on **each** of which the conclusion of [PhaseBridge](PhaseBridge.md) holds for this list. More precisely there are intervals $[H,H+T)$ with $H\to\infty$ and
$$
                 T\gg_b \frac{\log\log H}
                                     {(\log\log\log H)^{42}} .      \tag{1}
$$
Implicit constants may also depend on the fixed data. At each such $h$ put $P=b^h$. There is a multiple $Y$ of $P^2$ such that the effective drift on $[Y-P^2,Y)$ is $P-Dh-A$ and all points
$$
                              Y-\tau P-1-w                          \tag{2}
$$
meet under the same physical map $T_e$, allowing different step counts. The integer $Y$ can change with $h$. The auxiliary drift at $Y$ is constant throughout the construction.

Positive lower **natural** density of the heights at which all entrances reach a listed point need not intersect these intervals. A bounded gap between such heights suffices. Section 3 gives a quantitative necessary condition for avoiding this intersection, in terms of the number of exceptional records.

## 1. Choosing the interval

Take a fixed $d_0>e$ with $d_0\equiv2-A\bmod D$ and $d_0+A\ge0$. Choose $p_0$ sufficiently large in [RepeatedTranslations](RepeatedTranslations.md), $N_0=b^{p_0}$. Use [SingleDrift](SingleDrift.md) at $J=N_0^5$ to select $d\equiv1\bmod D$ and $n_*$. We have $d>d_0$, $d\in[J,2J]$, $n_*>m+2$ and its window $J^{1-o(1)}$ exceeds the error in (4) of RepeatedTranslations by an arbitrarily large factor. These choices are now fixed.

Let $p\to\infty$, $N=b^p$, and use the translations $T_j=s(jZ)-v$ of that theorem. Choose a power $B=b^l$ with $l=\lceil Np^{42}\rceil$, which eventually exceeds every input $r_j$ in magnitude in the sense $B>r_j$. Put
$$
       W=BZ,\qquad \Lambda=(W+v-d+1)/D,\qquad X=U b^\Lambda,
$$
where $U$ is the base-$b$ repunit of length $d-d_0$. By (1) and (5) there, the exponent $\Lambda$ is integral, tends to infinity and satisfies
$$
                     \log_b\Lambda\asymp_b Np^{42}.
$$
Choose $R\equiv1-d_0\bmod D$ within $D$ of $R_p+\delta N/2$ and set
$$
             H=(X-NW-R)/D,\qquad T=\lfloor\delta N/(4D)\rfloor .
$$
Since $X\equiv d-d_0\equiv R\bmod D$ and $D\mid W$, $H$ is an integer. We have $H\sim X/D$ and $\log_b\log_b H\asymp_b Np^{42}$, proving (1).

For $0\le i<T$ write $h=H+i$, $R'=R-Di$, so $Dh=X-NW-R'$. For **every** such $i$ and every pair,
$$
                        r_N=R'+A+F(w)+s(\tau)
$$
fits (3) of RepeatedTranslations for large $p$. The recursion we need is
$$
 \begin{split}
       u&=\tau-1-(N-j),\\
       r_{j-1}&=F(r_j)+T_j+
            \begin{cases}d_0+A+s(u-1),&u\ge1,\\0,&u\le0.\end{cases}
 \end{split}                                                       \tag{3}
$$
The extra terms are bounded nonnegative integers on a fixed number of initial steps. Thus every $r_j$ for $j\ge1$ lies in $[0,B)$, and for $K=m+2$ we get
$$
       r_0=-(K-k)d+O_b(N_0\log d),\qquad
                  2^k r_{N_0}\equiv\eta\bmod m .                   \tag{4}
$$
Here $\eta$ is the chosen representative of the cycle of $r_{N_0}$. The same representative works for the entire list. In fact $r_N\equiv -2\zeta-(\tau-1)\bmod m$, and while $u\ge1$ the extra term is $u+1\bmod m$, replacing a term $-u$ by $-(u-1)$ in the next residue. Hence
$$
                      r_{N_0}\equiv-2^{N-N_0+1}\zeta\bmod m .
$$

## 2. Physical positions

As in PhaseBridge choose the repunit $V$ of length $d_0-e$ and put
$$
                  \theta=(P-Dh-A+1-d_0)/D,\qquad
                             Y=V b^\theta P^2 .
$$
This is a positive integer exponent. The prefix immediately before $Y$ in units $P^2$ has weight $d_0-e-1+D\theta$, giving the specified drift. Immediately after $Y$ the drift in local coordinates is $d_0$ for a length $b^\theta P^2$.

From (2) the first step gives $Y-(\tau-1)P+y$ with
$$
          y=Dh-1-A-F(w)-s(\tau),\qquad X-1-y=NW+r_N .
$$
More generally the input at index $j$ of (3) has the form
$$
            Y-\max(u,0)P+y,\qquad X-1-y=jW+r_j .
$$
We have $0\le jW+r_j<b^\Lambda$ and $0\le y<X<P$, uniformly in the chosen interval for large $p$. Thus
$$
            s(y)=d-d_0-1+D\Lambda-s(jZ)-s(r_j).
$$
The update of $y$ is $F(y)-A-s(u-1)$ for $u\ge1$, and $F(y)+d_0$ otherwise. Substitution gives exactly (3), including the transition at the boundary.

After $N+1$ actual steps the position is $Y+X+z$ with $z=-1-r_0$. On the next $b^\Lambda$ positions from $Y+X$ the local drift is $d$. Equation (4) gives row $a=K-k$, with $z=ad+O_b(N_0\log d)$ inside the chosen window. Its corrected residue is
$$
                    2^{-a}(z+d)\equiv-2^{N_0-K}\eta\bmod m ,
$$
because $d\equiv1\bmod m$ and $r_0\equiv2^{N_0}r_{N_0}\bmod m$. All the paths therefore meet in $n_*-a$ further steps each. These last steps fit inside the final interval because the starting offsets, drift and step counts are bounded independently of $p$. This proves the theorem. $\square$

## 3. What a counterexample would require

Now use sufficiently large $b$ and the setting of [SimultaneousCoverage](SimultaneousCoverage.md) with
$$
 \begin{gathered}
 L=\log b,\qquad \sigma=\tfrac1{1000}(\log L/L)^{1/3},\quad
 n_*'=\lfloor b^{1-8\sigma}\rfloor,\qquad
                 J_0=\lfloor b\sigma\omega\rfloor ,\\
      J=\lfloor b\omega/100\rfloor,\qquad K'=\lfloor J/20\rfloor.
 \end{gathered}
$$
Here $L$ is the natural logarithm, $\omega=1-U-a_0/b$ on the full negative stable lift, and the period is $\ell=gu$, with $g$ minimal rotation orbits of size $u$. Take the early table at $A=C$ of [RankIntervals](RankIntervals.md) for (2). Use the single-cell sets and partial maps at $c_r+1,c_r+2$ in [LogarithmicCount, Section 1](LogarithmicCount.md), with $c_r$ the first exact unit coefficient on orbit $r$. Define
$$
   B_1(n)=\sum_r|\mathcal H_{1,n}(r)|,\qquad
   B_2(n)=\sum_r|\operatorname{im}G_{2,n}(r)| .
$$
Omit the terms at coefficients above $C$. The second count is of distinct high successors. Let $M=\lceil C_0 b/L\rceil+5$ as in [ShorterShifts](../comparison/ShorterShifts.md), and set $D_*=(M+1)b/K'$.

**Corollary.** There is an absolute $c>0$ such that on every label satisfying
$$
                       \ell\le c\min(g,n_*')\,\sigma L\omega^2        \tag{5}
$$
a failure of the meeting conjecture at any drift forces
$$
        B_2(H-1)+(1+D_*)B_1(H-1-M)
                   \gg J_0\min(g,n_*')\,T                           \tag{6}
$$
on the intervals just constructed, for all sufficiently large $p$. In particular,
$$
 \boxed{\quad
     B_1(n)+B_2(n)=o_b\!\left(
          \frac{\log\log n}{(\log\log\log n)^{42}}\right)
             \ \Longrightarrow\ \text{one class at every drift}.
       \quad}                                                       \tag{7}
$$
Here $o_b$ is as $n\to\infty$ at the fixed base. Condition (5) holds on every bounded period for sufficiently large $b$ by $\omega\gg\ell^{-2}$. There is no assumption on the relative sizes of the first exact coefficients in that assertion about (5).

Indeed, fix two nonmeeting starts at the offending drift and take the corresponding intervals in Sections 1–2. At every sufficiently large height in them, at least one path avoids all the points (2). Both paths have entered the preceding list of blocks with the usual stable phases and offsets at most $P+Dh+2b$. To check this, in units of $P^2$ the prefix immediately before $Y$ ends with $\theta$ maximal digits. The drift in the $j$th preceding block relative to the last one is $P-Dh-C-j$ for $0\le j\le n_*'+1$. All earlier steps have size $O_b(P)$ by digit length, and the final entrance bound follows from the preceding block's $2h$ lower digits. Thus the same failed run as in Sections 1–3 of SimultaneousCoverage is present. That argument is local to the list of blocks, as detailed also in [PhaseRouteCuts](PhaseRouteCuts.md).

Write $Z_i(n)$ for the sum over the same orbits of the losses at layer $i$ used in SimultaneousCoverage. With $x=H-1$, a failure at every height gives
$$
             \sum_{n=x}^{x+T-1}\big(Z_1(n)+Z_2(n)\big)
                      \gg J_0\min(g,n_*')\,T .                      \tag{8}
$$
We need the initial terms when summing the two recurrences of LogarithmicCount on this interval. The first gives
$$
                 \sum_{n=x-M}^{x+T-1} Z_1(n)
                         \le B_1(x-M)+(T+M)\ell .
$$
For the second put $E_n=\ell+(b/K')Z_1(n)$. The count of large misses used in that recurrence is at most $\sum_{j=1}^M E_{n-j}$, since a projected miss keeps its absolute deficit. Thus
$$
       \sum_{n=x}^{x+T-1} Z_2(n)
          \le B_2(x)+T\ell+(M+1)\sum_{n=x-M}^{x+T-1} E_n .
$$
In the resulting upper bound for (8) the term proportional to $(T+M)\ell$ is $O((b/(L\omega))(T+M)\ell)$ with an absolute constant. Since $T\to\infty$ at fixed base, (5) with a sufficiently small absolute $c$ absorbs this term into half the lower bound. This gives (6) and then (7) by (1). $\square$

The unbounded assertion in (7) is conditional. A bound on the average **loss** does not give the required bound on the **sizes** of the lists at the start of a prescribed interval. The [finite checks](verify_thick_bridges.py) include the interval accounting and the change of phases in (3)–(4).
