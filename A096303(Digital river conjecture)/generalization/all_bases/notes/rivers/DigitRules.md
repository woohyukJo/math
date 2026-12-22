# Neighboring pairs selected using digit sums

This extends [AffineWindows](AffineWindows.md) to formulas built from a fixed number of integer linear operations and evaluations of the digit sum. The first theorem keeps the coefficients fixed. The constants in a formula may change on each sampling interval. [DigitSpace](DigitSpace.md) removes the cancellation condition for fixed formulas without a rate. Intermediate expressions can have zero or negative slope.

Use $b\ge2$, $D=b-1$, $m$ the odd part of $D$, $s=s_b$ and $T_d(x)=x+s(x)+d$. For any integer $a$ let $w_b(a)$ be its signed part prime to $b$, with $w_b(0)=0$. Thus for $a\ne0$,
$$
 w_b(a)=a\bigg/\prod_{\pi\mid b}\pi^{v_\pi(|a|)} ,
$$
with the product over primes.

## 1. Formulas and conclusion

Write $d=d_0+ru$, where $r$ is a fixed positive integer and $u$ runs over $L$ consecutive integers. Allow a fixed list of auxiliary values computed in order, followed by the proposed left endpoint
$$
 Z_j=C_j+h_j u+\sum_{v<j}\gamma_{jv}s(Z_v),\qquad
 x=C+c u+\sum_j\beta_j s(Z_j).
 \tag{1}
$$
The coefficients are fixed integers. The constants $C_j,C,d_0$ are arbitrary integers. Only count parameters for which all the $Z_j$, $x$ and $d$ are nonnegative. All fractions use $L$ as the denominator. An edge $x,x+m$ is rising if $T_d(x+m)>T_d(x)$.

If $c=-pr$ for an integer $p\ge1$, impose the condition
$$
 \sum_j\beta_j w_b(h_j)+\sum_{i=0}^{p-1}w_b(c+ir)\ne0. \tag{2}
$$
There is no extra condition when $c\ge0$ or $-c/r$ is not an integer.

**Theorem.** Use $n=n(L)$ from [AffineWindows, Section 1](AffineWindows.md). The fraction of parameters where (1) gives a rising edge with distinct positions after $n+1$ steps is
$$
 O\left(\frac{\log(2n)}{\sqrt n}\right).
 \tag{3}
$$
The constant can depend on $b$, $r$, the list length and the coefficients, and is independent of the constant terms. A value $Z_j$ can itself depend on several earlier digit sums.

For example the formula
$$
 x=A+2d-s(d+B)+3s\big(d+C-s(d+B)\big)
$$
is allowed with arbitrary constants $A,B,C$ on the parameters where it is defined. For comparison, $x=A-d+s(d)$ has $c=-1$, $r=1$ and the left side of (2) equals zero. This illustrates why one must test the cancellation condition in the negative integer case.

## 2. Arithmetic separation with auxiliary values

Treat $x$ as the final auxiliary value. The main rows now start at $Y_0=T_d(x)$ and end at $Y_{n-1}=T_d^n(x)$. Their slopes are $a_i=c+(i+1)r$. Every main row includes the same auxiliary contribution $\sum_j\beta_j s(Z_j)+s(x)$ and the sum of the preceding main digit sums.

Use indices $q$ for all rows, auxiliaries first and then the main rows. Denote their slopes by $A_q$ and their lower triangular coefficients of feedback by $B_{qv}$, setting $B_{qv}=0$ for $v\ge q$. Thus for a change $\delta_v$ of high digit sums, the changes in the low affine terms are
$$
 b_q=\sum_v B_{qv}\delta_v .
$$
For each sufficiently late main target $k$, and each earlier row $i$, we need $A_i b_k-A_k b_i\ne0$ in some switch column. In expressions involving both lists, main indices refer to their original time when used as subscripts of $a$ and to their position in the whole list when used with $A,B$.

Assign roots as in [AffineCarries, Section 2](AffineCarries.md) at every row of nonzero slope, with weights
$$
 \lambda_v=A_i B_{kv}-A_k B_{iv}.
$$
Each root receives $\lambda_v\operatorname{sgn}(A_v)$. Their total weight is $A_i P_k-A_k P_i$ where
$$
 P_q=\sum_v B_{qv}w_b(A_v).
$$
If this is nonzero, the construction in Section 4 of that note gives the needed switch. It remains to discuss zero total weight.

For a main row of time $i$ we have
$$
 P_i=B_*+\sum_{0\le j<i} w_b(a_j),\qquad B_*=\sum_j\beta_j w_b(h_j)+w_b(c).
$$
By (5) of AffineCarries, after removing the common divisor of $c+r$ and $r$ as in that proof, $P_i$ grows quadratically with positive leading coefficient and
$$
 P_i/a_i=\eta_* i+O(1)
$$
for all sufficiently large $i$, where $\eta_*>0$. This holds also for $c+r=0$, by dividing through by $r$ to obtain the primitive progression $j$. If a main slope vanishes, its $P_i$ is nonzero by (2).

For an auxiliary $i$ with nonzero slope, the ratio $P_i/A_i$ is fixed, so its determinant with a late target cannot vanish. Auxiliary rows with zero slope can be omitted from the switch requests. Their treatment in the final mixing step is described below. For an earlier main time $i$, equality of ratios forces $i$ large and $t=k-i=O(1)$ when $k$ is large. As in AffineCarries,
$$
 \sum_{i\le j<k}w_b(a_j)=trP_i/a_i\gg ti,
$$
so there is a row in $[i,k)$ with $v\gg i$ roots and $v=O(i)$. Each such root has weight $a_i\gg i$. The auxiliary contributions to its residue class have bounded absolute sum because the two main rows have identical auxiliary coefficients, making their difference in the weights just $-tr$ times those coefficients. Earlier main roots have weights of magnitude $tr$. Thus cancellation would require $\gg i$ earlier main incidences for each of the $v$ roots. By the intersection estimate of AffineCarries, these incidences total only $O(i^{3/2})$ by removing the fixed common prime-to-$b$ factor and using the divisor bound there. This proves separation for every required pair beyond a fixed time. All thresholds in this argument depend only on the fixed coefficients and the base.

## 3. Keeping the early computations

We record the changes needed in [AffineMixing](AffineMixing.md), so the role of (2) is explicit.

* In Section 2 of that proof use the full ordered list of rows. The unaccounted contribution at the first two cuts has absolute value $O(nl)$ by the fixed coefficients and the bound on each low digit sum. Discard this margin at **both** ends for nonzero slopes. For any zero slope the possible quotient interval meets at most two blocks. Guess one, without conditioning. The number of such rows is bounded independently of $n$, so the total number of branches stays bounded. Because coefficients may have either sign, use signed constants and the Euclidean remainder. On inconsistent branches one can assign zero to a digit sum of a negative quotient. It is sufficient to have the identities on the parameters being counted, with the full sum over branches as an upper bound.
* In Section 3 use the switch requests just proved. There are $O(n^2)$ pairs and $n+O(1)$ rows, and the switch length is $O(n\log(2n))$. Each block still changes only its own digits. Use the feedback coefficients $B_{qv}$ to form the columns $b_q$ after grouping equal switch vectors. The same binomial smoothing and all the polynomial size bounds hold with changed constants.
* At the cut $P_2$ of Section 4 the unaccounted term has absolute value at most $O(l^{1+o(1)})$. Discard near both ends for nonzero original slopes and guess one of at most two quotients for each original zero slope. Each main row is now a nonzero vector. Indeed this follows from its first column when $a_i\ne0$, and otherwise from the determinant with a later target. The point mass estimate for avoidance of the ends modulo $S$ applies to **main** inputs, the only ones needed in the initial gap calculation.
* At the last cut $P_0$ an auxiliary row might be identically zero as a vector of coefficients. In that case the affine part is constant. Its quotient at $P_0$ after adding the feedback and reducing modulo $P_2$ takes at most two values, since the feedback has absolute value $O(nw)=o(P_0)$ and $P_0\mid P_2$. Guess this quotient, including possible wrap at $P_2$, and use its fixed digit sum throughout the branch. Its low residue is computed by the recurrence modulo $P_0$ using earlier high sums and low digits, just as for the other rows. This adds only a bounded number of branches. For all nonzero vectors use a two-sided margin as above.

Every nonzero earlier row has a nonzero determinant against the target in some pair of columns consisting of column zero and one other column. For an auxiliary row of zero original slope with a nonzero vector this holds because the target has nonzero first coordinate. Omit identically zero vectors from the list of earlier high sums in the Fourier step, since their high sums have been fixed by the guesses. Beyond a fixed initial segment the target has positive first coefficient at least the absolute values of all earlier first coefficients. The four choices of Section 5 of AffineMixing apply unchanged. The next main row always contains the target digit sum with coefficient one, giving the same independent uniform tail bound as in Section 6. The number of earlier high sums in Fourier inversion increases by at most the fixed list length. This does not affect the decay estimate.

On the rising event the first image has gap either $m$ or $2m$. Apply the argument in Section 1 of AffineWindows to both possible gaps starting at $Y_0$, and take the union of the two failure events. The uncontrolled initial segment has fixed length, and the bound on its gap is $O(\log(2n))$ off the exceptional sets. This proves (3). $\square$

## 4. What the restriction means for a possible counterexample

On the dyadic intervals of [RankDensity, Section 5](RankDensity.md), each fixed list (1) satisfying the hypotheses can give a rising witness only on $o(X)$ drifts, uniformly in its constants. Indeed a pair in the test stays below its boundary throughout the first $n+1$ steps. The same holds for any bounded number of such lists and choices of coefficients from a fixed finite set. One may split the drifts by a fixed modulus first, absorbing the residue into the constants and taking the modulus as $r$.

This conclusion includes rules using nested digit sums. For instance a bounded number of floor divisions by fixed integers can be included by enumerating the remainders **provided** the resulting branches can be written in (1) with integer coefficients and meet the stated slope condition. No closure under arbitrary division is assumed. The rank test itself uses an unbounded computation to select a pair. There is no proof here that the selection is expressible by a bounded list.

## 5. Allowing the description length to increase

Here is a uniform version of the preceding argument. Write $J$ for the number of auxiliary values in (1), excluding $x$. Assume
$$
 J\le(\log_2 n)/100,\qquad
 H=2+\max(1,r,|c|,|h_j|,|\beta_j|,|\gamma_{jv}|)\le n^{1/100}.
 \tag{4}
$$
We keep (2) when applicable. The arbitrary additive constants remain unrestricted. Under (4) the fraction in the theorem is $O_b(n^{-1/4})$.

**Uniformity in Section 2.** The following bounds justify taking the first mixed target at $k_0=\lceil n^{1/5}\rceil$. Put $g=\gcd(|c+r|,r)$, $R=r/g$ and $u_*=w_b(g)$. For all sufficiently large $n$ we may use $J\le n^{1/100}$, but $J$ need not be below $H$. For the estimates in this paragraph enlarge $H$ to $\max(H,J)$, still at most $n^{1/100}$. Every auxiliary $P_q$ and $B_*$ are $O(H^3)$. For main indices $i\ge 2(1+|c+r|/r)$ the summation estimate of AffineCarries gives
$$
 P_i/a_i=\eta\frac{u_*}{2g}i+O_b(H^3),\qquad \eta\asymp_b 1 .
$$
For earlier nonzero slopes the ratio is $O_b(H^3)$ by direct summation. Since $u_*/g\ge1/H$, equality of ratios with a target $k\ge k_0$ requires two main indices with $t=k-i\ll_b H^4$ and $i\ge k/2$. In that case
$$
 P_k-P_i=trP_i/a_i\gg_b t R u_* i.
$$
The largest number of roots of a row in $[i,k)$ is therefore $u_*v$ with $v\asymp_b Ri$. Each of its residues sees auxiliary weight of magnitude at most $O(trH^2)=O_b(H^7)$, negligible compared with $a_i\gg i$. The same incidence count as before forces $i\ll_b Rt^2\ll_b H^9$, impossible. This proves the asserted uniform threshold.

**Uniformity in Section 3.** The list has $n+O(\log n)$ rows and all slopes are $O(n^{1+1/100})$. The switch length is still $O_b(n\log(2n))$ and the vectors take at most $\exp(O_b(n\log(2n)))$ values. In all cuts the sum of the absolute feedback coefficients in one row is $O(n+H^2)=O(n)$. Thus the same margins, with fixed constant factors, suffice. For example the high-sum changes have size $O_b(n\log(2n))$ per row, the new entries of a column are $O_b(n^2\log(2n))$, and the row sums remain polynomial. At the final Fourier step $a_k\le 2n^{9/8}$ and there are at most $n+O(\log n)$ earlier coordinates. All discarded probabilities per branch are still $o_b(n^{-2})$.

At each of the four cuts at most $J+2$ rows can require a binary guess, so the total cost factor is at most $2^{4(J+2)}=O(n^{1/25})$. Each law gives failure probability $O_b(n^{1/5}\log(2n)/\sqrt n)$, using the early gap bound and the two choices for the first gap. The product is $O_b(n^{-1/4})$, as claimed.

**Application to short programs.** For each dyadic interval $[X,2X)$ put $n=n(X)$ and choose any common menu of at most $\log_2 n$ integer constants, even after seeing all exit maps on this interval. The allowed inputs are $d$ and these constants. One instruction takes a sum, a difference or the digit sum of a previous value or input, with nonnegative arguments required for digit sums. Use at most
$$
 s_*=\left\lfloor\frac{\log_2 n}{100\log_2\log_2 n}\right\rfloor
$$
instructions. The program and its output register can be chosen separately at each drift. Require (2) in the negative integer case, taking $u=d$ and $r=1$.

To see how (4) applies, introduce a formal variable for the result of each digit sum. Between digit sums every computed quantity is an integer linear combination of earlier formal variables, $d$, and constants. Each addition or subtraction can at most double the largest previous absolute coefficient. Hence the coefficients are at most $2^{s_*}$ and $J\le s_*$. Both bounds in (4) hold eventually. With $m_*=\lceil\log_2 n\rceil+s_*+1$ available registers, the number of syntactic choices including the output is at most
$$
 (s_*+1)m_*(3m_*^2)^{s_*}\le n^{1/25}
$$
for sufficiently large $n$. By the uniform estimate and a union bound, the fraction of drifts for which **any** allowed program gives a rising witness to [RankDensity, Section 5](RankDensity.md) is $O_b(n^{-1/5})$. Indeed each candidate in the tested domain stays below the exit boundary through time $n+1$.

In particular, a hypothetical counterexample would force almost every large drift in these intervals to require a different kind of witness. This concerns a restricted way of computing an integer from the drift. It is not a lower bound on general algorithms, nor is any growth assumption made on the additive constants in the common menu.
