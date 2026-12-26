# Choosing an intermediate lag at almost every translate

Fix any radix $b\ge2$, put $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$, $T_d(x)=F(x)+d$. For two fixed integer shifts $a_0,b_0$ and fixed finite lists of integers form
$$
 \begin{array}{ll}
 A_0=X+a_0,& A_{i+1}=F(A_i)+a_{i+1}\quad (0\le i<r),\\
 B_0=X+b_0,& B_{i+1}=F(B_i)+b_{i+1}\quad (0\le i<s_*).
 \end{array} \tag{1}
$$
Here $r\ge0$, $s_*=r+q$ and $q\ge2$. The shifts in these two preliminary calculations can have either sign. All inputs are nonnegative for large $X$. Put $A=A_r$, $B=B_{s_*}$. Fix an integer $1\le k<q$ and a drift residue $\rho\bmod D$.

**Theorem.** For a proportion tending to one of the integers $X\in[1,M]$ there exists a positive integer $d\equiv\rho\bmod D$ with
$$
              d=\left(\frac qk-1+o(1)\right)\frac D2\log_b M \tag{2}
$$
such that, whenever
$$
                        2^k(A+\rho)\equiv B+\rho\pmod m, \tag{3}
$$
the two orbits meet with exactly this lag,
$$
                         T_d^{\,j+k}(A)=T_d^{\,j}(B) . \tag{4}
$$
One may impose $0\le j\le\log_b M$ for all sufficiently large $M$. The assertion remains true on any fixed arithmetic progression of $X$. Condition (3) is necessary, and is determined by $X\bmod m$.

The common drift is chosen using the two preliminary paths and $k$ extra steps of one of them. The location of their near encounter is random under translation. A separate set of digits gives fresh uniform residues on the **subsequent** path even after the drift choice. The theorem is for a prescribed pair. The drift can depend on that pair.

## 1. The accessible digit positions

First take $X$ uniform on $[0,b^N)$ and let $N\to\infty$. We can discard events of probability tending to zero. All constants below may depend on the fixed data. Put
$$
 \ell=\lceil3\log_b N\rceil,\quad
 X=Z b^\ell+U,\quad S=s(Z)=kV+v,\qquad 0\le v<k .
$$
Thus $U$ is uniform on $[0,b^\ell)$ and independent of $Z$. With probability tending to one $S=(D/2)N+O(N^{2/3})$. Work in low coordinates obtained by removing $Zb^\ell$. The steps in (1) add $S$ as well as the indicated constants to $F$ in these coordinates. A subsequent step at drift $d$ adds $S+d$. For any fixed number of steps and $d=O(N)$ this is valid outside a set of probability $O(N/b^\ell)$, by excluding $U$ within a sufficiently large constant times $N$ of either end.

Let $d_*$ be the integer in the specified residue class nearest
$$
                  (q/k-1)(S+D\ell/2)
$$
with a deterministic choice in a tie. We first allow all $d=d_*+Da$, $|a|\le\ell$. These positive drifts satisfy (2). Each low input or output in the calculations of $T_d^k(A)$ and $B$, and any fixed number of further steps from $B$, has the form
$$
                        U+c_i V+O(\ell). \tag{5}
$$
Indeed the digit sums of the low parts are at most $D\ell$ and $(q/k-1)S=(q-k)V+O(1)$. Here are the integer coefficients in (5).

* At column $i$ of either preliminary calculation it is $ki$.
* After $j$ further steps from $A$ it is $kr+jq$, $0\le j\le k$.
* After $j$ further steps from $B$ it is $ks_*+jq$, $j\ge0$.

In particular both proposed meeting positions have coefficient $ks_*$. The **last input** before $B$ has coefficient $k(s_*-1)$ which is absent from every input to the calculation of $T_d^k(A)$. The last such input has coefficient $ks_*-q<ks_*-k$. This is the use of $k<q$.

Put $t=\lfloor(\log_b N)/6\rfloor$. We may require for all the finitely many distinct coefficients $c_i$ that $U+c_iV$ modulo $b^t$ stay farther than $C\ell$ from either end, for any fixed $C$. The probability cost is $O_C(\ell/b^t)$ by independence of $U$. Choose $C$ large enough for all errors in (5), uniformly over our drift list. Hence these errors never affect the digits at places $t$ and above. All comparisons of low digits below retain the digit sums of the upper parts in their updates.

## 2. Independent changes at a specified coefficient

We give the construction for any finite set of distinct nonnegative coefficients in (5) and any chosen one $c_*$ of them. There is a pair of fixed digit assignments, with the same digits of $V$, that change the sum $s(U+c_*V)$ by $D$, while leaving all other sums unchanged. They agree in their outgoing carries and leave all digits below the chosen positions unchanged.

Choose a fixed $a$ with $b^a>2\max c_i+2$. Use two fields of length $a+2$, each preceded at its low end by enough zero digits in both variables to clear the incoming carries. The carries for slope $c_i$ are at most $c_i$ by induction on the digits. Inside each field the digits of $V$ give the integer $1$. For $j=a,a+1$ set $u_j=b^j-c_*-1$. Compare the two assignments of the fields of $U$
$$
                       (u_a+1,u_{a+1}),\qquad (u_a,u_{a+1}+1).
$$
All products and sums fit inside the fields. At coefficient $c_i$, increasing $u_j$ by one changes the digit sum by
$$
                     1-D\nu_b(b^j+c_i-c_*).
$$
For $c_i\ne c_*$ the two orders agree because $0<|c_i-c_*|<b^a$. At $c_*$ the difference between the two assignments is $D$. The choices also preserve $U\bmod D$. For actual expressions with the error term in (5), when that term is held fixed the same changes apply, by the low-digit exclusion in Section 1.

Reserve disjoint groups of these fixed fields between places $t$ and $2t-1$, with a positive fraction of the groups for each desired coefficient. The number of groups per coefficient is $\gg\ell$. With probability tending to one, for each coefficient $\gg\ell$ groups have one of the two prescribed assignments. To see this, $V\bmod b^{2t}$ and $v$ are jointly within $o(1)$ in total variation of uniform independent choices. In fact $S$ is a sum of $N-\ell$ independent uniform digits. For $M_0=k b^{2t}$ a nontrivial character of this sum modulo $M_0$ has mean of magnitude at most $\exp(-c_b(N-\ell)/M_0^2)$, for a positive constant $c_b$, by using the two digit values zero and one in the squared magnitude of the digit average. Fourier inversion and $M_0=O(N^{1/3})$ suffice. With uniform digits the successful group counts have positive fixed success probability and concentration by the variance bound.

Expose $Z$ in full and all the digits of $U$ except the orientations of successful groups. On a successful group reveal only that one of the two assignments occurred. The remaining orientations are independent fair bits **exactly**, since we are conditioning on the entire $V$ and the two assignments use the same $V$. The outer end exclusions can use only digits above $2t-1$ of $U$, rounding their lengths up to multiples of $b^{2t}$. The low-digit exclusions use only the digits below $t$. Thus these restrictions do not condition on the hidden bits.

## 3. Finding a bounded gap

Write $Y_a=T_{d_*+Da}^k(A)$ using the actual positions. Given any $\varepsilon>0$, choose a fixed $C_0$ sufficiently large. Except for probability less than $\varepsilon+o(1)$ the two values $Y_a-B$ at
$$
                       a=\pm\lceil C_0\sqrt\ell\rceil
$$
have opposite signs, negative at the left and positive at the right. Indeed for any fixed $c_i$ the digit sum of $(U+c_iV)\bmod b^\ell$ has mean $D\ell/2$ and variance $O_b(\ell)$. In the actual positions, the effect of the $O(\ell)$ perturbations on these sums is $O(\log\ell)$ with probability $1-o(1)$, simultaneously for all allowed $a$. Exclude the $O(\ell)$ end positions modulo $b^{\lceil3\log_b\ell\rceil}$ and only those low digits can change. The difference between the numbers of low digit sums in $Y_a$ and $B$ is $k-q$. The choice of $d_*$ cancels the means and the corresponding contribution from $S$. Chebyshev's inequality on the fixed list proves the sign assertion.

Choose the first $a$ in this shorter interval with $Y_a\ge B$, using the left endpoint if no such index exists. The map $a\mapsto Y_a$ need not be monotone. We show that the selected gap is bounded in probability, in the following precise sense: for any desired error first choose $C_0$, then a constant $R$, so that $|Y_a-B|\le R$ except on a set of at most that error in the limit superior.

For this we use two estimates. First, for a fixed $a$ in the search interval the jumps
$$
                             J_a=|Y_{a+1}-Y_a|
$$
have uniformly vanishing first-moment tails on the outer end restrictions of Section 1,
$$
           \lim_{R\to\infty}\limsup_{N\to\infty}
                \sup_a\mathbb E[J_a{\bf1}_{J_a>R}\,{\bf1}_{\rm ends}]=0 . \tag{6}
$$
Here the restriction concerns the position of $U$ away from the two ends. Conditional on $Z$, the drift for fixed $a$ is fixed. For each of the boundedly many inputs, the probability on this restriction of being within $C_1 j$ of a multiple of $b^j$ is $O((1+j)b^{-j})$ for $1\le j\le\ell/2$ and fixed $C_1$.

For the latter estimate, partition the uniform $U$ into blocks of length $b^{2j}$. On each, every low expression has initial slope one in the free integer of this block and adds a fixed number of previous digit sums. Fix the quotients modulo this block length in order of the inputs. After previous quotients are fixed, the pending lower digit sums have total at most $O(j)$, so partition at the at most two relevant multiples of $b^{2j}$ and discard $O(j)$ points next to them. At each step there are only a bounded number of pieces. On a final piece the residue of an expression differs from a translate of the free integer by at most $O(j)$ modulo $b^j$. This proves the probability bound, including partial end pieces, as in [DigitSteering, Section 2](DigitSteering.md). The constants are uniform in $Z$. When the indicated close approaches are absent on the first path, changing the drift by $D$ changes each input by $O(j)$: induct on the fixed number of steps, using that the two digit sums can differ only in their last $j$ digits. Choose $C_1$ larger than the resulting constants. This gives exponential tails up to a fixed multiple of $\ell$, and the direct bound $J_a=O(1+\ell)$ covers the remaining tail using $j=\lfloor\ell/2\rfloor$. This proves (6).

Second, hide the orientations from Section 2 for coefficient $k(s_*-1)$, exposing the other ones for now. Neither $Y_a-U$ for **any** of the drift choices nor the input to the last step of the second path minus $U$ changes with those orientations. This follows by induction on their calculations, since no earlier input has the chosen coefficient. But $B-U$ changes by $D$ times a binomial variable with $\gg\ell$ fair trials. In particular its largest conditional atom is $O(\ell^{-1/2})$. For a fixed $a$ the conditional probability of $Y_a<B\le Y_{a+1}$ with $J_a>R$ is therefore at most
$$
                      O(\ell^{-1/2})(1+J_a){\bf1}_{J_a>R} .
$$
Sum over the $O(C_0\sqrt\ell)$ possible jumps. On removing the conditioning, (6) makes this bound arbitrarily small for fixed $C_0$ by increasing $R$. The cases with too few successful groups or failed digit exclusions cost $o(1)$ just once. Together with the bracketing signs this proves the assertion.

## 4. Fresh digits after the selected drift

Fix a number $n$ of further observations and a power $W=b^f$, both independent of $N$. In Section 2 reserve additional independent families of groups for the coefficients
$$
                         ks_*+jq,\qquad 0\le j<n.
$$
They can be included from the beginning, keeping a positive fraction for every coefficient. Reveal all orientations except these additional ones. The choice of drift, the selected gap and condition (3) are unchanged by the remaining orientations. In particular the orientation changes at coefficient $ks_*$ affect the sum **at** the position $B$, whereas the decisions above use just the position and the preceding sums.

Consider the gap after one further step,
$$
                    G_1=F(Y_a)-F(B).
$$
On the good digit restrictions both inputs have the same upper part above the last $t$ digits, by (5) at coefficient $ks_*$. The gap $G_1$ is therefore also fixed under the remaining orientations. It is bounded in probability: on $|Y_a-B|\le R$ it suffices that $B$ avoid the $R$ positions on either side of a multiple of $b^j$. The same digit estimate used for (6) bounds the probability of the latter event by $O((R+j+1)b^{-j})$ for fixed $j$. Then $|G_1|\le R+Dj$.

Conditional on these exposures, the residues modulo $W$ of the first $n$ future positions from $B$ at the selected drift converge jointly to independent uniforms. At the step with input coefficient $ks_*+jq$, expose just the hidden bits of this family. Earlier positions modulo $W$ are fixed. The current input differs by a multiple of $b^t$ under these changes and its digit sum adds $D$ times a binomial variable with $\gg\ell$ trials. The next residue is uniform up to $o(1)$ by $(D,W)=1$ and the binomial Fourier bound at a fixed modulus. Later families leave it unchanged. Induction proves the joint statement with uniform errors for every fixed $n,W$.

When (3) holds, $m\mid G_1$. Conditional on a bounded $G_1$ we now have exactly the coupling situation of [LocalMeeting, Section 1](LocalMeeting.md), from the first future position. Its signed gap argument gives failure probability at most $O_b((1+|G_1|)/\sqrt n)+o_N(1)$ with $W=b^{\lceil2\log_b n\rceil}$. For any requested error choose the constants for the two gap bounds first, then $n$ large, then $N$ large. The number of additional steps is at most $n+1$. This proves (4) with probability tending to one under the stated step budget.

Finally, take $b^{N-1}\le M<b^N$. Any exceptional proportion in the full interval costs at most a factor $b$ on restriction to $[1,M]$, and a fixed progression costs at most another fixed factor. If necessary take the observation budget $n+1$ below $N-1$. This proves the theorem. $\square$

## 5. At the last physical carry

Take any two pairs $(\tau_A,w_A),(\tau_B,w_B)$ of [PhaseBridge](PhaseBridge.md) at a fixed coefficient $C$. Let $\tau_B-\tau_A=q\ge2$, and let $\chi_A,\chi_B$ denote their physical phases on first arrival at the far side of $Y$. Explicitly, for a pair $(\tau,w)$,
$$
                   \chi=2^\tau(1-C-\tau-w)\bmod m .
$$
Suppose $1\le k<q$ and $2^k\chi_A=\chi_B\bmod m$. For a set of exponents $h$ of natural density one there is a placement at the fixed external drift $e$ which makes the two pairs meet.

Indeed write $H=Dh$, $P=b^h$. At the first arrival above $Y$ the offset from a given pair is obtained from
$$
                H-1-C-F(w)-s(\tau)
$$
by $\tau-1$ updates $x\mapsto F(x)-C-s(u-1)$ for $u=\tau-1,\ldots,1$. Thus the two offsets have precisely form (1) with $X=H$. Use (2) on this progression with residue $\rho=2-C\bmod D$. The congruence is (3), and for large $h$ we can take $d>e$. With $V$ a repunit of length $d-e$, put
$$
           Y=V b^\theta P^2,\qquad \theta=(P-H-C+1-d)/D .
$$
The common drift in (4) acts in local coordinates above $Y$, and the two preliminary walks occur in the preceding block. The length available is more than enough for the stated time bound. To interpret the density assertion with no upper bound $M$ attached to a placement, use (2) with $M$ tending to infinity. One can restrict first to $\sqrt M\le H\le M$, losing a vanishing fraction, so $d=O_b(\log H)$ and the required number of further steps is $O_b(\log H)$.

For each **fixed finite list** of admissible pairwise tests, the same density-one set of heights works for all tests, with a possibly different choice of $d$ in each test. This follows by a finite union bound. This qualification matters when the list arriving at the cut depends on the later choice of drift.

The [integer checks](verify_intermediate_lag.py) cover the separated slopes, the two-field changes with incoming carries, the progression condition and the realization at the physical cut. They do not use a simulation to infer the density-one conclusion.
