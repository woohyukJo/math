# The meeting criterion from base $2^{24}$

**Status.** Hand proof candidate with finite integer and rational checks. The argument covers all periods. It has not been formalized in Lean. Its numerical subclaims concern entire ranges of parameters and do not require enumerating the individual bases in this range.

**Theorem.** Let $b\ge 2^{24}=16\,777\,216$ be an integer and write $b-1=2^\alpha m$ with $m$ odd. For the digit sum $s_b$ put $T_e(x)=x+s_b(x)+e$, where $e\ge0$ is a fixed integer. For any integers $x,y\ge0$ with $x+e,y+e>0$,
$$
 \boxed{\quad T_e^i(x)=T_e^j(y)\ \text{for some }i,j\ge0
    \quad\Longleftrightarrow\quad
             x+e\equiv2^k(y+e)\pmod m\ \text{for some }k\ge0 .\quad}
$$

Necessity follows by reducing $T_e(x)+e$ modulo $m$ and using invertibility of two. For sufficiency use [ThreeDigits](ThreeDigits.md) from $2^{25}$ and [AlignedZero](../../../zero_cycle/notes/AlignedZero.md) on the zero label in any radix. In the remaining range take
$$
             B=2^{24}\le b<2B,\qquad D=b-1,\qquad P=b/\ell ,
$$
where $\ell$ is the period of the prescribed nonzero doubling label. This is also the period of its negative stable lift. The cases are as follows.

| Period ratio | Argument |
|---|---|
| $P<2$ | [BlockEntrance](BlockEntrance.md) uses the full unit group. |
| $2\le P<48$ | Sections 1–3 below combine a change of slope with the oscillatory error and retain three higher digits. |
| $48\le P<512$ | [MatchedRange, Section 1](MatchedRange.md) aligns the phase clocks and retains four higher digits. |
| $P\ge512$ | [MatchedRange, Section 2](MatchedRange.md) uses the original mean with five digits and [two exponents for the fast comparison](../comparison/TwoExponents.md). |

## 1. The width after three more digits

Assume $2\le P<48$. Use the centered field $f$ and $G=Rf$ of [CoherentSpectrum](../comparison/CoherentSpectrum.md). Take the full-mean error $d$ in that note, so $d<.023$. The mean of the original field $f_0$ has the same error bound relative to $1/2-x$, so $\lambda=\min_z\operatorname{avg}_i\{z-\alpha_i\}\ge.5-d$. By [FirstDrop](../comparison/FirstDrop.md) and [LayeredProfile, (1)](../comparison/LayeredProfile.md),
$$
 \begin{gathered}
 .077<p_1<.087,\quad .118<d_1<.128,\quad
             G(x)-G_-(x+1+\theta)\ge1/3\quad(\theta>0),\\
 p_2<.031408+d<.055,\qquad d_2<.0225,\qquad
                   q_2-1>q=\max(.0018,.0163-d).
 \end{gathered}                                                     \tag{1}
$$
Here the subscripts refer to successive rotations beginning with $f$.

Apply [DigitProfile](../comparison/DigitProfile.md) with input $G$ and three fractional parts, writing $a_i,Q_i,w_i$ for its cost, upper threshold and rounded width. Start at $a_1=p_2$, $Q_1=q_2$ and $w_1=d_2$. Take
$$
                             r=.000096 .
$$
By (1) the first positive gain can be taken as $\min(u,1/2)/5$ by [SignedEntrance, Section 6](SignedEntrance.md). The two-hit tests with eight subdivisions and depth 21 need numerators 181 and 1595 in units of $1/B$. They work at $r-2/D$ with times below $1/10$ in the next units. As in [ThreeDigits, Section 1](ThreeDigits.md), this gives the construction of both subsequent returns and the unwrapped launch $Z_3$ at $a_3-r$.

To bound negative velocity, use the notation of (8)–(11) of DigitProfile. At $q_1+x$, $x>0$, the negative speed of $G$ is bounded by $.50+x$ since $q_1\le1+.087-.118$ and the lower affine constant is $.5-d$. For the ordinary rotation $RG$ apply the descent argument of ThreeDigits with $t\mapsto\log(1+t/1.50)$. The second and third iterates from one exceed $.128+.165$ and $.128+.05$ respectively. Therefore
$$
       M_1(x)\le1/2\quad (0<x\le.165),\qquad
       M_1(x)\le1/3\quad (0<x\le.05).
$$
Using the one-cell bound through $w_1$ in [RoundedDescent](../comparison/RoundedDescent.md) gives $w_2\le s=.0225/4+23/B$. The speed bound $V=10$ of that note applies at both transitions here since $Q_j\le1+p_2$. The one-cell time error is $22/B$ and the extra $1/B$ pays for width rounding.

To obtain a velocity bound at the next level use 24 equal cells on $[0,1]$ and take the step function $M$ with values at their right endpoints given by the smallest of the available estimates for $M_1(x)$ above and $.58+x$. The latter follows from $Q_1-(.5-d)<.58$ and preservation of the exponential lower bounds as in LayeredProfile. Apply (11) with
$$
                 t\longmapsto\max\left(0,\int_0^t
                            \frac{dx}{1+M(x)}-45/B\right).
$$
The eighth iterate from one exceeds $.030966>.0225+s$. Thus $M_2(x)\le1/8$ through $s$. Using the one-cell estimate again gives
$$
 \begin{split}
      w_3&\le s/9+23/B<.00063,\qquad a_3\le p_2,\\
      a_3-w_3-r&\ge q_2-1-3r-46/B>0,\qquad
                       Z_3(u)\ge2/b\quad(1/10\le u\le1).
 \end{split}                                                       \tag{2}
$$
The lower bound uses the two losses $r+23/B$ in $Q_j$ and ensures the required cost bounds at each stage of construction.

## 2. Translation back to the integer recurrence

Use the charge $C_{\rm sp}$ from the applicable row in (2) of CoherentSpectrum and put
$$
 \begin{split}
 \eta_2&=1/(88\pi)+(C_{\rm sp}-1.91)/\sqrt b+1.91/4096+260/b,\\
 \eta&=\eta_2+7.68/\sqrt b+2600/b,\\
 d_-&=\lfloor b(a_3-w_3-r-\eta)-32\rfloor,\qquad
 d_+=\lceil b(a_3+\eta)+8\rceil,\qquad C=1-d_- .
 \end{split}                                                       \tag{3}
$$
The order, units and exact identities are those of [ThreeDigits, Sections 2–3](ThreeDigits.md). In particular we use target $b^5$, period $b^4$, signed line length $w_3+20/b$ and the fresh height $b^5/(4b)$. The reversal induction has $505b<b^4/4$ and the recovery time $16b^3+1<20b^3$.

Here are the transfer estimates with the improved drop. Let
$$
 h=3.84/\sqrt b,\quad R_*=(1.013\cdot3.62/h+460)/b,\quad
                         \rho=3R_*,\quad g_0=R_*+711/b .
$$
The arguments have magnitude below $3.07$ even after the mismatch adjustment by $a_3<.055$, (2), and $\rho<.003$. As in ThreeDigits the lowest clock fraction compensates the extra unit. The signed line has argument $a_3-r-1$. The geometric bounds give $|Y'|,|1-Y'|<3.60$ on the references, so $3.62$ suffices for the continuous part of the argument speed with the geometric factor $\gamma=1+1/b+1/b^2$ included. We have $g_0<.001$ and
$$
                      h+(b/D)(\rho+g_0)+1/b<\eta-\eta_2 .
$$

On a piece of an excursion cut at the shifted and actual integer clocks, use groups of at most $\lfloor bh/3.62\rfloor$ whole blocks. By CoherentSpectrum each group costs $1.012/b$. We justify the fixed allowance $230/b$ per piece. The reference has two monotone parts and total variation at most $3.60$. On a monotone portion of variation $V_0$ at most $\lfloor V_0\rfloor+1$ distinct integer heights can be visited. The one-sided spatial staircase changes at most once there per height, counting both portions at a turning point. Thus there are at most six changes. Omitting partial ends and both incident blocks per change costs at most $14\cdot15/b$ since $11+3.60+1/3<15$. At most 15 further groups account for the division into runs. As $bh>10000$, we may use $1.013$ instead of $1.012$ for the rate after rounding the maximum group length downwards. With $2T+3$ pieces, (1) now bounds the adverse increase by
$$
           R_*T+690/b-(\rho T-\rho)/3
                    =R_*+690/b<g_0-20/b .
$$
The order-five upper return, reversed return and signed launch of ThreeDigits therefore apply with these parameters. The ordinary start is covered by allowing a first negative output through clock $b^4$ as in that proof. The two unbounded-order inductions yield common early exit at $C$ and $2-d_+\le c_i\le C$ on each orbit.

## 3. The harmonic test

Write $g_*=\min_i g_i$ for the least first fast coefficient among the rotation orbits and $c=\min_i c_i$. The size hypotheses of [HarmonicEntrance](HarmonicEntrance.md) hold by (2)–(3), $\eta<.017$, $d_+/b<.073$, and $g_i\le\lceil b/2\rceil+8$. Use $g_*/b>\lambda-\beta$ by [RewardShift, Section 4](../comparison/RewardShift.md) and its [intermediate bounds](../comparison/verify_reward_shift.py). For the twelve successive rows of CoherentSpectrum the choices are
$$
       10^4\beta=(250,250,175,125,99,72,52,44,44,38,35,35).
$$
The loss at the row beginning at 8 is used throughout that row. Precisely, one takes the best bound whose lower endpoint is no larger than the left endpoint of the row.

With $N\le3\cdot25^2$ from [CircularReturns](CircularReturns.md), take
$$
 \begin{split}
    G_*&=.5-d+q-3r-\beta-\eta-100/B,\\
    W_*&=.00063+r+2\eta+1950/B .
 \end{split}
$$
Here $G_*\le(g_*-C)/b$ by (2)–(3) and $W_*\ge(C-c+N+3)/b$. The first reserve covers $46/B$ and the rounding in $d_-$. The second uses $3\cdot25^2+45<1950$.

Use the five radix intervals with successive endpoints $B/32$ times $32,33,36,42,52,64$. Evaluate $\eta$ at the lower endpoint. Use the weight $\exp(-u/b)$ and the parameter choice in [MatchedRange, Section 3](MatchedRange.md) with the corresponding upper endpoint in the logarithm. All 60 bounds pass. The largest left side of $uW_*<\sigma(q',j)$ is below $.927574$ and the smallest difference is above $.005312$. This proves the theorem. $\square$

**Reproduction.** Run [the entrance checks](verify_uniform_entrance.py) and [the shorter-period checks](verify_matched_range.py) with Python assertions enabled. The three spectra are computed separately by [the full grid command](../comparison/CoherentGrid.md). The argument for $P<2$ uses the earlier [block checks](verify_block_entrance.py).
