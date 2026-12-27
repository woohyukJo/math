# Consecutive heights of length at least a power of the logarithm

Use the data of [ThickBridges](ThickBridges.md). Fix $b\ge4$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, a drift $e\ge0$, an integer $A$, and any finite list of pairs $(\tau,w_*)$ with
$$
             \tau\ge1,\quad w_*\ge0,\quad
                  \zeta=1-A-\tau-w_*\bmod m\in\mathcal R
$$
on one nonzero doubling cycle. Write $T_e(x)=x+s(x)+e$.

**Theorem.** For some $c>0$ there are intervals of integer heights $[H,H+T)$ with $H\to\infty$ and
$$
                  \boxed{\qquad T\ge(\log H)^c .\qquad}              \tag{1}
$$
For **every** $h$ of each interval, with $P=b^h$, one can choose a multiple $Y$ of $P^2$ such that the effective drift on $[Y-P^2,Y)$ is $P-Dh-A$, and **all** points
$$
                         Y-\tau P-1-w_*                             \tag{2}
$$
meet under the one physical map $T_e$. The choices of $Y$ may depend on $h$. The exponent $c$ is independent of the growing parameters.

This improves [LongPlacements](LongPlacements.md). The difference in the construction is that the entire multiplier for $N=b^p$ steps occupies $O_b(p)$ digits, allowing the fixed data in the constant. An addition with separated digit positions compresses the initial range to $O_b(p)$. Two changes of size about $p^{7/4}$ are then spread over intervals of length about $p^{9/10}$. Between them the trajectory is kept near a power of $b$. Smaller corrections control the accumulated displacement on intervals where the earlier digit choices also act.

## 1. The short final list

Fix the final data of [RepeatedTranslations](RepeatedTranslations.md) as in Section 1 of ThickBridges, including its large starting order $p_0$, $N_0=b^{p_0}$, constant $\delta_0=10^{-7}$, and final drift $d\equiv1\bmod D$. In particular its final phase adjustment uses [SingleDrift](SingleDrift.md). Fix $d_0>e$ with $d_0\equiv2-A\bmod D$, $d_0+A\ge0$, taking $p_0$ so large that $d>d_0$.

Let $k$ tend to infinity and put
$$
 \begin{gathered}
 p=b^k,\quad N=b^p,\qquad
 u=\lfloor\log_b(p/k^{300})\rfloor,\quad M=b^u,\qquad
 B_u=b^{u+40\lceil\log_b(u+2)\rceil+40p_0},\\
 w=b^{\lfloor k/20\rfloor},\qquad
 f=b^{\lfloor9k/10\rfloor},\qquad B=b^{\lfloor7k/4\rfloor} .
 \end{gathered}
$$
In particular $f=o(M)$ and $M\ll_b B_u\ll_b M k^{40}=o(p)$.

Use the translations of RepeatedTranslations at order $u$. By [CarryCost, Section 2](CarryCost.md) take $M/2\le j_0\le3M/4$, $j_0\equiv2\bmod b$, satisfying its (7). Keep the integer column coefficients of that section for indices below $j_0$, set the translation at $j_0$ to zero, and discard coefficients above it. This uses one adjustment to the coefficient at $j_0$ since its diagonal is $D$. Write $E(j)$ for the resulting signed sum of the columns of [MultipleSums](MultipleSums.md), using cutoff $p$. Thus $E$ is the desired translation for $j<j_0$ and $E(j_0)=0$.

We need the bounds
$$
 \begin{split}
  &\sum_{i\le j_0}|c_i|\ll_b M k^{41},\qquad
             \sum_{i\le j_0}|c_i|/i\ll_b k^{42},\\
  &\sum_{j\in I}|E(j)|\ll_b |I| k^{42}+M k^{41},\\
  &\sum_{j=j_0}^{j_0+Y-1}|E(j)|\ll_b k^{43}Y
                 \quad(1\le Y\le M/4) .                            \tag{3}
 \end{split}
$$
Here $c_i$ denotes the modified integer coefficient and $I\subset[1,p)$ is any interval of integers. For the first line use (6) of CarryCost, since the size of the adjustment is bounded by the old total and $j_0\ge M/2$. Every index contributing at $j$ divides $j$, so summing over multiples gives the second line. In the last line the new coefficient at $j_0$ does not occur after the first index in the sum. All other terms are bounded by the absolute column sum used to choose $j_0$ in that note. A signed difference of two digit sums implements $E$ using $O_b(M k^{42})$ digits, including padding for products through $p$.

The required entry at the end of our construction is
$$
                       r_{j_0-1}=B_u+\delta_0 M/8+o(M).             \tag{4}
$$
Indeed the remaining translations for $j_0-1,\ldots,1$ are exactly those of RepeatedTranslations. Section 3 of CarryCost checks the interior entry (4), including the fact that it begins at a group boundary. This use needs only $u\to\infty$, since the argument from this point concerns the order $u$ alone.

## 2. Specifying the translations through $p-1$

Take $a$ to be the least multiple of $w$ at least $j_0$. This fits [MeanWindows](MeanWindows.md), and $a+f<2a<p-f$ for large $k$. Use the cells of length $w$ on $[a,p)$. The intervals
$$
       I_q=[qa,q(a+f))\cap[1,p),\qquad L_+=[p-f,p)
$$
are unions of these cells. The intervals $I_q$ are pairwise disjoint. Some $I_q$ with $q\ge2$ can intersect $L_+$.

Apply Section 3 of MeanWindows to $E$, using (3) for its hypotheses. In addition to the cells selected by $E$, mark all cells in $I_q$ for $q\ge2$ and propagate marks under integer dilation as there. The total marked length is bounded by $p^{9/10}k^{O(1)}$. In the central interval
$$
                           [a+f,p-f)
$$
prescribe target $-9Dk/8$ per step in unmarked cells and zero in marked cells. Prescribe zero on $I_1$ and $L_+$, regardless of marks. Denote the corrected function, including $E$, by $F_0$. Its whole-cell discrepancies sum to $O_b(w)$ on any consecutive string. Its partial-cell sums are $o(p)$ everywhere and at most $p^{1/3}$ in absolute value on unmarked cells. On $I_1$ the partial-cell sums are in fact $o(M)$, by (5) there without earlier columns and the last bound in (3).

Add two functions from Section 2 of MeanWindows.

1. On $L_+$ use just the top interval with total target $B+C_5 p$, where $C_5$ is a sufficiently large **fixed** constant chosen in Section 3.
2. On $I_1$ use the function with total target $-B+B_u+\delta_0 M/8$, including its coefficients on the $I_q$ for $q\ge2$.

Call the resulting sum $F_1$, still equal to $E$ below $a$. On $L_+$ the sum of $F_1$ is $B+C_5p+o(p)$. On the whole interval $I_1$ the sum is $-B+B_u+\delta_0 M/8+o(M)$. On any subinterval of $L_+$ the sum differs from its length times $(B+C_5p)/f$ by $o(p)$, and on any subinterval of $I_1$ the corresponding error is $o(M)$. Indeed the two rounding errors are $O(f)$ over the whole respective intervals and the valuation errors in (2)–(3) there are $p^{17/20}k^{O(1)}$. On the repeated intervals the second function has sum equal to length plus an error of that same order. Thus even the possible overlap at the top contributes $o(M)$.

For the central interval it will be useful to group each whole $I_q$ there, $q\ge2$, into a single piece. Also group any part truncated at the top of the central interval in the same way. All other cells are separate pieces. In a full repeated piece the sum from the second function is nonnegative. The error on a partial one could be larger than $p^{1/2}$ but is $o(M)$, and a truncated piece occurs only at the start in the decreasing order. The sum of the absolute values of the **whole-piece sums** of the second function is $p^{9/10} k^{O(1)}=o(M)$ here. Its subinterval sums are also $o(M)$. These facts concern only the central interval and exclude $I_1$.

The signed implementation of $F_1$ through $p-1$ needs at most
$$
      O_b(Mk^{42})+p^{19/20}k^{O(1)}+p^{17/20}k^{O(1)}
                             <p/k^4                                \tag{5}
$$
digits per word, eventually. In particular its two words $U,V$ give $D\mid s(U)-s(V)$ by the prescribed value at one. The shifts have been chosen as functions of the index, before any trajectory is run.

## 3. Coming down from $N$

Apply [CarryMask](CarryMask.md) with $C=10(D+1)$ and the two words in (5). We obtain $Z,v,L$ of that note, with
$$
        \log_b Z+v+L=O_b(p),\quad L\ge 3p,\quad
        D\mid Z,v,\quad (Z,b)=1,\qquad
        T_j=s(jZ)-v=F_1(j)\quad(1\le j<p).
$$
Use recurrence (3) of CarryMask in descending order through $j=1$ from any $0\le r_N\le 5DN$, allowing the fixed initial additions of ThickBridges. In particular the negative update uses $\nu_b(j)$, since $Z$ is prime to $b$. We have
$$
                            |r_{p-1}|\le C_4 p .
$$
The constant $C_4$ in (4) there and $L/p$ can be fixed before choosing $C_5$, because only the length bound $p/k^4$ was used. Choose $C_5>2C_4+10$, then increase $k$ to obtain (5) for this choice. All individual $|T_j|$ are $O_b(p)$ through $N$.

Over the remaining $p-1$ steps all states have magnitude at most $p^3$ by first crossing, since the signed rule changes a state by $O_b(p)$ up to that bound. Thus all digit costs apart from the negative-side term $D(L+\nu_b(j))$ are $O_b(k)$. On $L_+$ the lower bound on the final state is $B+(C_5-C_4)p-o(p)$, by summing the translation and using $fk=o(p)$. For the upper bound, if there is a negative input start the sum at the **last** such input. Its own value is nonpositive, the extra gain is $O_b(p)$ and all remaining translations together are at most $B+C_5p+o(p)$ by the subinterval estimate. Otherwise use the whole interval. Thus at the beginning of the central interval the state is
$$
                             B+z,\qquad p\le z\le C_6p             \tag{6}
$$
for a fixed constant $C_6$.

## 4. Contraction around the positive power

Throughout the central interval we will have $r=B+z$ with $|z|\le C_7p$ for a sufficiently large constant $C_7$. We prove this by a first-failure argument. In particular the **ordinary** update applies, even when $z<0$. The two relevant costs are
$$
 s(B+z)=
 \begin{cases}1+s(z),&0\le z<B,\\
 D\lfloor7k/4\rfloor-s(-1-z),&-B\le z<0 .
 \end{cases}                                                       \tag{7}
$$
On any one unmarked cell the oscillation of $z$ is at most $2p^{1/3}$ by Section 2 and $O_b(wk)$ for the digit gains. On any one ordinary marked cell or grouped piece the oscillation is $o(p)$, using the partial-cell bounds on $F_0$, its zero targets, the bounds on the additional function, and the fact that the longest group costs $p^{9/10} k^{O(1)}$ steps.

For the lower bound the possibly truncated first piece costs $o(p)$ in net displacement. If it is present the state is still above $B+p/2$ immediately after it. Every remaining marked piece has zero target for $F_0$ and nonnegative total additional translation. Digit gains on these pieces are nonnegative. If an unmarked cell begins at $z\le-3p^{1/3}$, its inputs are negative in the $z$ coordinate. Until a first proposed endpoint below $-p^{1/2}$ their magnitudes are at most $2p^{1/2}$. By (7) the digit gain per step is at least $5Dk/4-O_b(1)$, larger than the target cost $9Dk/8$.

Consequently no piece endpoint can be below $-p^{1/2}$. Indeed take the last preceding endpoint above $-3p^{1/3}$. In the next piece the net decrease is at most $O_b(wk)$, by the lower bound on the translations for a whole piece. In all subsequent whole pieces use the preceding digit-gain estimate or the marked-piece bound. The summed rounding error over the whole consecutive string is $O_b(w)$, since all pieces consist of whole cells. This excludes the proposed endpoint. The same calculation works up to any earlier proposed failure of the provisional bound.

For the upper bound, whenever an unmarked cell begins at $z\ge3p^{1/3}$, all its inputs have $z\ge0$, with digit gains at most $Dk+O_b(1)$ by the provisional bound. Thus apart from cumulative rounding error this cell decreases $z$ by at least $Dkw/10$ for large $k$. Over **all** marked pieces the total positive allowance including digit gains, the extra translations and even separate whole-cell rounding errors is at most
$$
                              p^{9/10}k^{O(1)}=o(M).
$$
Here separate errors of $O_b(w)$ per cell fit since the marked length already counts all those cells. These bounds prove the provisional upper estimate. From any last endpoint below $3p^{1/3}$ the next whole piece can increase the value by at most $O_b(wk)+o(M)$, and subsequent cells above this level have only the marked allowance and the cumulative rounding error. In the absence of such an endpoint use (6). Together with the lower bound and the within-piece oscillation estimates this excludes any first failure by taking $C_7>C_6+10$.

Finally the unmarked cells account for $p-o(p)$ steps. If all their starting positions were above $3p^{1/3}$ the resulting decrease would exceed the initial allowance in (6) and the total marked allowance. The last-endpoint argument therefore gives $z=o(M)$ at the end, also using the lower bound. This is the required precision before $I_1$.

## 5. Entering the short program and returning to the river

At entry to $I_1$ the state is $B+o(M)$. On this interval the total gain apart from the translations is $O_b(fk)=o(M)$ as long as the state stays nonnegative. Every partial sum of translations from the beginning of this interval is at least $-B+B_u+\delta_0 M/8-o(M)$ by Section 2. Hence the state stays positive and ends at $B_u+\delta_0 M/8+o(M)$. Between $a-1$ and $j_0$ inclusive there are fewer than $w$ unused indices, on which $F_1=E$. They cost $o(M)$ altogether by (3). This proves (4).

The rest of the recursion gives exactly the phase and endpoint conclusion of [RepeatedTranslations, (4)](RepeatedTranslations.md). In fact at every index the signed update doubles the residue of $r_j$ modulo $D$ apart from the specified first additions. All the translations are multiples of $D$.

Use the physical construction of [ThickBridges, Sections 1–2](ThickBridges.md) with $W=b^L Z$, $\Lambda=(W+v-d+1)/D$, and $X=U_* b^\Lambda$ for the repunit $U_*$ of length $d-d_0$. Set
$$
   R_*\equiv1-d_0\bmod D,\qquad |R_*-3DN|\le D,\qquad
   H=(X-NW-R_*)/D,\qquad T=N .
$$
We have $D\mid X-NW-R_*$ since $d\equiv1\bmod D$. For each $h=H+i$, $0\le i<N$, take the initial value $r_N=R_*-Di+A+F(w_*)+s(\tau)$, where $F(x)=x+s(x)$. This is inside $[0,5DN]$. As in [CarryCost, Section 4](CarryCost.md), $X-1-y=jW+r_j$ gives exactly the signed update for an input $y$ in the physical computation. Indeed $|r_j|<b^L$ and for negative $r_j$ the digit sum of $jW+r_j$ is $s(jZ)-1+D(L+\nu_b(j))-s(-1-r_j)$. The shifts before reaching $Y$ are the fixed nonnegative additions in (3) of ThickBridges. The remaining part enters the rows at drift $d$ with the prescribed corrections, giving a common visit for (2).

Now $H\sim X/D$ and $\log_b H=O_b(W)=b^{O_b(p)}$, whereas $T=b^p$. This proves (1). $\square$

## 6. Consequence for the general problem

Take a sufficiently large base and the hypothesis (5) of ThickBridges, which includes every bounded period for sufficiently large bases. For the two record counts $B_1,B_2$ defined in that note, a counterexample at any drift would require some $c>0$ with
$$
            B_1(n)+B_2(n)\ge(\log n)^c
                          \quad\text{at arbitrarily large }n .
$$
This follows by (6) there on the intervals just proved, decreasing $c$ to absorb constants and the two bounded shifts of the indices. Thus on these labels a bound $(\log n)^{o(1)}$ for the sum of the sizes at every large order would suffice. The existing mean bounds on their losses do not give this. Nor does (1) by itself imply an intersection with a set of positive lower density.

The [finite computations](verify_power_placements.py) test the placement identities, the control of the two sides of the intermediate power, and the length accounting. The interval bound is a hand argument. No numerical cutoff on $b$ or on $k$ is inferred from these tests.
