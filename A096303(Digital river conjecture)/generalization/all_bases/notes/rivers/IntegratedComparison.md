# A uniform radix bound from an integrated comparison

**Status.** Hand proof candidate with rational checks, covering all nonnegative drifts. The proof has not been verified in Lean. No minimality is claimed for the bound on the base.

**Theorem.** For every integer $b\ge2^{64}$, write $D=b-1=2^\alpha m$ with $m$ odd. Put $T_e(x)=x+s_b(x)+e$ on nonnegative integers with $x+e>0$, where $e$ is a fixed nonnegative integer. Then
$$
 \boxed{\quad
   \exists i,j\ge0:\ T_e^i(x)=T_e^j(y)
       \quad\Longleftrightarrow\quad
   \exists k\ge0:\ x+e\equiv2^k(y+e)\pmod m .
                  \quad}                                           \tag{1}
$$

By [PeriodicBarrier](PeriodicBarrier.md) it suffices to consider $2^{64}\le b<2^{80}$. The same physical proof will apply. The new ingredients are a shorter period for each Fourier frequency, a stronger lower bound on downward motion and an integral which gains at every clock boundary. All choices below apply to an arbitrary doubling cycle, without computing a list of cycles in the range of bases.

## 1. The cost interval on a given cycle

Use any nonzero label of $x+e\bmod m$ and take its negative lift divisible by $2^\alpha$ modulo $D$. Write $\ell$ for its period, $P=b/\ell$ and $R=\lceil\log_2 D\rceil\le80$. Use the actual cycle measure in every case. The quantities $p_i,q_i,d_i=1+p_i-q_i,\Lambda$ refer to [RotationIteration](../comparison/RotationIteration.md), with $d_i$ a width. As in [RelativeWidth](../comparison/RelativeWidth.md) use
$$
       \lambda=1-\sup_z\operatorname{avg}_i\{z+x_i\},\qquad
          \omega=\lambda+\Lambda ,
$$
where $x_i$ are the phase fractions. Choose the final scale $k$ and error $\varepsilon$ by the following table. At a shared endpoint either applicable row may be used.
$$
 \begin{array}{l|cc}
  \text{condition}&k&1/\varepsilon\\\hline
   P\ge3\cdot2^{20},\quad d_1\le1/16 &6&46000\\
   P\ge3\cdot2^{20},\quad d_1>1/16 &7&10000\\
   2^{21}\le P\le3\cdot2^{20}&7&10000\\
   2^{18}\le P\le2^{21}&7&2200\\
   50000\le P\le2^{18}&7&840\\
   P\le50000&7&640
 \end{array}                                                       \tag{2}
$$
Put $p=p_{k-1}, q=q_{k-1}, d=d_{k-1}$. Use
$$
       \delta_-=\lfloor b(q-1-\varepsilon)\rfloor,\qquad
       \delta_+=\lceil b(p+\varepsilon)\rceil,\qquad C=1-\delta_- .
$$
We will prove the common early condition at $C$ and the linear upper bound on exact peaks at $1-\delta_+$ in the notation of PeriodicBarrier, Section 1.

Let $c$ denote the minimum of the exact finite-peak thresholds, and $g_*$ the minimum of the first fast coefficients $g_i$ on the rotation orbits. The two comparisons imply, by [FoldedWeights, (6)](../comparison/FoldedWeights.md),
$$
  C-c\le b(d+2\varepsilon)+1,\qquad
       g_*-c>b(\omega-\eta-d-\varepsilon)-2,\qquad
       \eta=
       \begin{cases}
               2^{-17}&P\ge2^{21},\\
               0.012 &P<2^{21}.
       \end{cases}                                                 \tag{3}
$$

For precision the first row of (2) uses two bounds. At $d_1\le1/32$, $\omega\ge1/160$ and $d\le\omega/900$. Otherwise $\omega\ge1/96$ and $d\le\omega/320$. These are the same proportional width estimates as in PeriodicBarrier, (4), using $R\le80$. In the second row $\omega\ge1/32$. Indeed Section 1 of RelativeWidth gives $\omega\ge d_1/2$ at $H\le1/9$ and $\omega\ge1/24$ otherwise. In the third through sixth rows use respectively $1/32,0.14,0.345,0.43$ by [FoldedWeights, (7)](../comparison/FoldedWeights.md). In the second and third rows take $d\le3\omega/2048$, and throughout the last three use $d\le2^{-13}$. All the absolute widths are at most $2^{-13}$ by the same scalar recursion as before.

For [WiderGap](WiderGap.md) take $N$ as there, $N\le3\cdot80^2$. Use $r=b^{-1/(g_*-c)}$, $U=C-c+N+1$, $W=C-c+2$. Substitution of the above bounds in (3), with $\log b<56$, gives
$$
                           U\log(1/r)<0.46 .                        \tag{4}
$$
The [rational check](verify_integrated_comparison.py) includes each of the seven upper ratios. Then $U+W+2\le b$, $L_r r^{g_*-c}<1$ and $r^{-U}+r^b<1+r^W$ as in PeriodicBarrier. Also $\max_i g_i-c<0.68b$, $C\le\lceil b/3\rceil$ and $c+D-1\ge\lceil b/2\rceil+8$ follow from $-1/8\le\Lambda\le1/6$, $d\le2^{-13}$ and the same upper bound on $g_i$. This verifies the implication from the two comparisons to meeting.

## 2. Number of periods and accuracy

We spell out the changed bounds for the signed digit estimates. Use the domain (5) of [EightScales](EightScales.md) with the following changes:
$$
 \begin{gathered}
    |a|\le2+1.1(k-j),\qquad |X|\le12(N_j+1),\\
    N_2=5\cdot2^{34},\quad N_3=2^{38},\quad N_4=2^{40},\quad
        N_{k-1}=N_k=2^{37},\qquad N_5=2^{43}\quad(k=7).
 \end{gathered}                                                     \tag{5}
$$
Here $a$ is the normalized cost at scale $j$, $X$ is height in units of $b^j$, $t$ is time in units of $b^{j-1}$, and the time interval is contained in $[0,N_j]$. The unscaled input may be adjusted by $9b$ and the increment is at most $11b$ in magnitude. The ordinary, reverse and signed comparisons at the original scale have cost bounded in magnitude by $2b$, as in PeriodicBarrier. The period assertion at $j<k$ requires lower displacement at least $n f_{j-1}(a+\eta_j)-1.001$ and upper displacement at most $n f_{j-1,-}(a-\eta_j)+1.001$ on every initial integer number $n\le N_j$ of periods.

Put $G=2^{-35}$, $v_*=32G/\varepsilon$. On every $1\le i\le k-2$ we have the directed speed bounds at distance $\varepsilon/8$ from the two individual sign thresholds with magnitude at least $v_*$, by [PeriodBarrier, Section 1](../comparison/PeriodBarrier.md) and the [rate computation](../comparison/verify_velocity_bounds.py). Indeed at $k=6$ use $2^{-19}$ through index four and at $k=7$ use $2^{-17}$ through index five. We have $4/G<b\varepsilon/32$.

At level two use [FoldedWeights, Section 3](../comparison/FoldedWeights.md). This gives the local one-sided estimates, with the integer parts of the inputs retained, and gives the period assertion with the following bounds. Use $e_2,E_2$ of (4) or (5) there, according to $P\ge20000$ or $P<20000$. We have
$$
          E_2<\varepsilon/90,\qquad
          \eta_2=
          \begin{cases}
          13/P+132N_2/b&P\ge20000,\\
          0.00066&P<20000 .
          \end{cases}                                              \tag{6}
$$
Both displayed values cover $e_2+4E_2$. The first bound in (6) follows directly from (2) at the smallest applicable $P$ in each case. The endpoint displacement error is at most $1+3E_2<1.001$.

For $3\le j\le k$ define
$$
   \Delta_j=N_{j-1}/b,\qquad
   e_j=\eta_{j-1}+14N_j/b+12\Delta_j,\qquad
   E_j=1.01/N_{j-1}.
$$
For $3\le j<k$ take
$$
 \begin{array}{c|rrrr}
            j&3&4&5&6\\\hline
            K_j&120&2400&65536&3000000
 \end{array}
 \qquad
 \theta_j=14K_j/N_{j-1},\qquad
 r_j=\theta_j+10\Delta_j+10/b,\qquad
                    \eta_j=e_j+r_j+3\theta_j .                    \tag{7}
$$
The elementary checks for this allocation give
$$
        e_j,\eta_j<9\varepsilon/16,\qquad E_j<G/2\quad(j\ge3)        \tag{8}
$$
whenever defined, with the bound on $e_2$ as well. The worst constants in (7) use only $b=2^{64}$. Because of (6), for checking (8) it suffices to use the smallest $P$ in each row, with the last row divided at $P=20000$.

## 3. The integral estimate

The local cell calculation is that of [EffectiveScales, Section 4](../comparison/EffectiveScales.md). Take consecutive groups of at most $N_{j-1}$ complete aligned blocks inside any requested subinterval of one time period. The duration of a group is at most $\Delta_j$. Translate both origins. For the effective normalized cost the rounding error from $Z(t_{\rm start})+m$ is at most $14N_j/b$, where $Z=\{t\}+a-X$ and $m$ is the relevant extremum of $\lfloor w_i/b^j\rfloor$ for the adjusted inputs. This follows as in (5) of PeriodicBarrier since $|X|\le12(N_j+1)$. The translated cost differs from $a$ by at most $1.1$ since $\{t\}\in[0,1]$ and
$$
                   -1-12\Delta_j-9/b\le m-X(t_{\rm start})
                                            \le12\Delta_j+9/b .
$$
The new height starts in $[0,1)$ and has scaled speed bounded by 11. This verifies (5) at the preceding level. Use the preceding period assertion. The oscillation of $Z$ is at most $12\Delta_j$ and
$$
                  1.001(1/N_{j-1}+1/b)+100/b<E_j .                \tag{9}
$$
Thus the lower integral bound on a group uses $f_{j-2}(Z+e_j+m)$ with $m$ the maximum, and the upper one uses $f_{j-2,-}(Z-e_j+m)$ with $m$ the minimum. The total error on the requested subinterval, including at most two partial end blocks, is at most $E_j$. This form of the allowance includes the oscillation already.

To establish the period assertion at $j<k$, begin the corresponding reference $Y$ at the initial height, with velocity input $f_{j-2}$ and cost $A=a+\eta_j$ or $A=a-\eta_j$. In [IntegratedDrop](../comparison/IntegratedDrop.md) take $V=10$, which bounds the two required Lipschitz constants and the oscillation by [GeometricThreshold, (2)](../comparison/GeometricThreshold.md) and $|A|<6.5$ for $j\ge3$. In a strip
$$
                   r_j\le Y-X\le r_j+2\theta_j ,
$$
the integer part $m$ is at most $\lfloor Y(t)-\theta_j\rfloor$ at every time of the group by $10\Delta_j+9/b<r_j-\theta_j$. Also
$$
                   Z(t)+e_j\le \{t\}+A-Y(t)-\theta_j .
$$
For $X-Y$ in the same interval use the minimum $m\ge\lfloor Y(t)+\theta_j\rfloor$ and the reversed inequality for $Z(t)-e_j$. These are exactly the two surpluses in (1) of IntegratedDrop. On the omitted end pieces the $100/b$ in (9) covers the actual displacement, reference and surplus integrals.

At radius $\theta_j/8$ the velocity drop has magnitude at least $1/K_j$ by [DescentGrid, (2)](../comparison/DescentGrid.md). Indeed the four radii are at least $2^{-32},2^{-28},2^{-24},2^{-22}$ respectively. Thus
$$
                E_j=\frac{1.01}{N_{j-1}}<
                    \frac{3\theta_j}{4 V K_j}=\frac{1.05}{N_{j-1}} .
$$
Apply (3) of IntegratedDrop. The gap remains below $r_j+2\theta_j<0.001$ for the whole comparison. The finite extremal inequalities therefore prove the desired period assertion. This closes the induction. At the last level only the local estimate is used.


## 4. Application at the physical scales

Apply the continuation argument of [PeriodicBarrier, Sections 3–4](PeriodicBarrier.md). We check the changed margins here. For $3\le j\le k$ the local estimates on a nonnegative strip have argument allowance $e_j\le9\varepsilon/16$ and error $E_j<G/2$. The adjustment $9/b$ fits the intermediate targets. On signed inputs the lower allowance uses $m\le0$, and $m\le-1$ on any subinterval where $X\le-12b/b^k$. These give [PeriodBarrier, (3)](../comparison/PeriodBarrier.md) and its signed variant on the last scale, since $v_*\varepsilon/32=G$. We have $f_{k-2,-}(p)<1$ by $\omega>0$. The two reflected bounds and the return following a higher carry thus use the same periodic barrier as before.

At level two use (6) with the first-quarter count protection. The lower reference at $\Lambda-\varepsilon/4$ is at least $\varepsilon/64$ from the first quarter on and ends at least at $\varepsilon/16$. The initial ordinary omission is at most $(\lceil\log_2(2b)\rceil+4)/b\le86/b<G/16$ at every level. Thus $E_2+86/b<\varepsilon/64$ suffices to keep the first level positive through the first period. At subsequent scales the reference stays above $2G$ after time $\varepsilon/16$ as in PeriodicBarrier. In the initial climb use the same margins $\xi_2=\varepsilon/64$ and $\xi_j=\varepsilon(1/16+(j-3)/128)$ for $3\le j\le k$. The first difference $3\varepsilon/64$ exceeds $2E_2+22/b$, and all later differences exceed $2E_{j-1}+22/b$. With $e_{j-1}\le9\varepsilon/16$ the protective strips still use the positive sign at distance $\varepsilon/8$ or more. Hence the climb reaches $b^k$ within $4/G$ periods of $b^{k-1}$ clocks.

For the large-order step take $B=b^k$, $M=b^{k-1}$ and $\rho=\varepsilon/32$. The remaining conditions are
$$
        (100k+5)b<\rho B/4,\qquad
         8\rho^{-1}b^3+1<(G/16)M,\qquad 12b/B<G/16 .
$$
They hold already at $b=2^{64}$, $k=6$, $\varepsilon=1/46000$. The reverse endpoint is again at most $(d+\rho)B$ in deficit, so the signed launch of PeriodBarrier, Section 3, applies with the same argument and error allowances. This gives the common early condition, including the one-digit test for negative count from [SingleCost](SingleCost.md). The upper-floor proof of EffectiveTail applies with the periodic ceiling of PeriodicBarrier and gives the required linear bound. These arguments use the radix only through the verified margins and $k\ge6$.

This proves both hypotheses of Section 1, and hence meeting on the chosen nonzero label by WiderGap. Use [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) for zero. Necessity follows from doubling of the shifted residue on each update. This proves (1). $\square$

The [checks](verify_integrated_comparison.py) verify every parameter choice, the velocity and cost inequalities, and the physical endpoint margins. The two uses of a period in this argument are distinct. The phase sequence has period $\ell$ and an interval of its fractional clock has length one in the comparison. None of the estimates requires divisibility of the clock length by $\ell$.
