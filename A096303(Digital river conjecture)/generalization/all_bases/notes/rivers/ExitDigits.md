# A uniform bound for exit ranks and a restriction on the digits of distinct exits

Use $D=b-1$, $m$ its odd part, $T_d(x)=x+s_b(x)+d$ and any one nonzero doubling label $\mathcal R\bmod m$. Write $\ell=|\mathcal R|$. Use the natural first exits of [NaturalRanks](NaturalRanks.md). At integers $a,k\ge1$ with $J=a+Dk\le b^k$, the input set is all starts of this label at drift $a$ below $J$. The exit is the first position at or above $b^k$, minus $b^k$. Write $A(a,k)\subset[0,J)$ for the exit set and $R(a,k)$ for its size.

## 1. Uniform ranks on a region of exponents

**Theorem.** For every sufficiently large $b$ and every fixed $0<\gamma<1$,
$$
                R(a,k)\ll_{b,\gamma}1\qquad(1\le a\le k^\gamma). \tag{1}
$$
This concerns the entire finite exit image, including distinct exits that may merge later. A uniform bound for the permanent classes alone would not give (1).

**Proof.** Fix $\gamma<\alpha<\beta<1$. Over the integer heights
$$
                    \alpha\log_b k\le h\le\beta\log_b k
$$
the sum of the exceptional-position counts in [FiniteClasses, Sections 2–3](FiniteClasses.md) is $O_b(\log k)$. This follows by the estimate for the whole initial interval, with $n=h-1$. Thus some such $h$ has $O_{b,\gamma}(1)$ exceptional positions. The other possibilities are in the bounded early list.

Put $P=b^h$ and take the natural test there with drift $d$ within $D$ below $P/3$, in the required class modulo $D$, and exponent $u=(P+Dh-C-d)/D$. It has bounded rank, and $d,u\asymp_b P$. For large $k$ the relations
$$
              d>a,\qquad u+d-a\le k,\qquad
                       k\le\psi(u),\qquad
              \psi(u)=u+\lfloor(b^u+1)/D\rfloor
$$
hold uniformly for the indicated $a$. Apply the propagation of NaturalRanks, (1), with $d-a$ units. This proves (1). $\square$

It follows that the nondecreasing integer minimum $\rho(a)=\min_k R(a,k)$ in NaturalRanks is eventually constant on each label. This does not give a growth estimate for the **first** minimizing exponent.

We also need a common larger domain. Let $F_{a,k}^{H}$ be the same exit on the starts of the label below an integer $H\le b^{k-1}$. Its rank is still bounded under the hypothesis of (1) for sufficiently large $k$. Indeed all these starts are in the first child of size $b^{k-1}$, which delivers offsets below $a+D(k-1)$. They are therefore valid inputs for the second child, at drift $a+1$. Apply (1) there with any fixed exponent strictly between $\gamma$ and one, and then use determinism through the remaining children.

## 2. Fixed test drifts acting on many exit sets

Fix a positive drift $a_*$ and a large integer $X$. Use all $J\in[X,2X]$ with $J\equiv a_*\bmod D$, and put
$$
                      S_J=A(a_*,(J-a_*)/D).
$$
The discussion also works with $a_*$ depending on $X$ in the range below. Let $\mathcal D$ be **any** finite set of test drifts
$$
             a_*+1\le d\le X^\gamma,\qquad d\equiv a_*+1\bmod D .
$$
For all but $O_{b,\gamma}(|\mathcal D|)$ indices $J$, simultaneously for all $d\in\mathcal D$, the distinct members of $S_J$ stay disjoint under $T_d$ through their first exits at
$$
                            b^{(J-d+1)/D}. \tag{2}
$$
The sets $S_J$ are fixed before the test drifts are chosen. This assertion does not require every rank across the drift range to be the same.

For a proof take $a=d-1$, $k=(J-a)/D$, $H=3X$. Then
$$
                          S_J\subset\operatorname{im} F_{a,k}^{H}. \tag{3}
$$
If $a=a_*$ this is immediate. Otherwise at the end of the block for $S_J$ the last block of width $b^k$ has drift $a$, because its prefix consists of $(a-a_*)/D$ maximal digits. The earlier step bound is $J\ll b^k$. Every start under consideration reaches this last block at an offset below $J$, with the correct shifted label, proving (3).

At fixed $a,H$ the ranks of $F_{a,k}^{H}$ are nonincreasing with $k$ by restriction to the first child and continuation. Their first value in the test interval is bounded by Section 1 since $k\asymp_b X$, with a slightly larger exponent than $\gamma$ if necessary. Whenever the ranks for $k,k+1$ agree, the second child of the parent acts injectively on the entire image of the first. Its drift is $a+1=d$. The label and the exit bound are correct since a first exit changes the local phase from a residue computed with prefix zero to one computed with prefix one. Any meeting through the specified exits would give identical second-child outputs. The number of strict drops is bounded, and the union bound over $d$ proves the claim.

If some drift $e<a_*$ has $q$ pairwise disjoint orbits of this label, $|S_J|\ge q$ for all sufficiently large $J$, by [ExitCertificate, Section 1](ExitCertificate.md). The argument uses the same set of exits for every test of such a $J$.

## 3. A simultaneous digit restriction

Choose $1/2<\alpha<\beta<1$ and an integer $A$ allowed by [LinearRows](LinearRows.md) on this label, for instance $A=b$. Require $a_*\equiv-A\bmod D$. For a power index $h$ write
$$
 P_h=b^h,\qquad d_h=P_h-Dh-A,\qquad
                \alpha\log_b X\le h\le\beta\log_b X .
$$
For large $X$ these are eligible test drifts in Section 2 with any $\gamma\in(\beta,1)$. Let $\epsilon_b$ be the constant of LinearRows, reduced to be less than $1/4$. For all but $O_{b,\alpha,\beta}(\log X)$ of the indicated $J$, every distinct pair $x,y\in S_J$ fails the following test at **every** such $h$:
$$
 \begin{split}
  &|x-iP_h|\le\epsilon_b P_h,\qquad
                  |y-jP_h|\le\epsilon_b P_h\quad\text{for some }i,j\ge0,\\
  & j-i\equiv \lambda(x,y)\pmod\ell,\qquad
           2^{\lambda(x,y)}(x+a_*+1)\equiv y+a_*+1\pmod m . \tag{4}
 \end{split}
$$
Indeed $d_h\equiv a_*+1\bmod D$ and $x,y<2X$, so $i,j\le2X/P_h+1\le\epsilon_b P_h$ for all large $X$. LinearRows, (2), would give a meeting well before (2) here. This contradicts Section 2.

## 4. How many pairs can fail all tests?

There is a number $\delta>0$ depending only on the fixed parameters for which the number of pairs of nonnegative integers $x,y<2X$ on the label at drift $a_*+1$ failing (4) at every tested $h$ is
$$
                                      O(X^{2-\delta}). \tag{5}
$$
Thus (4) supplies a chosen single drift for almost all pairs, allowing unequal phases. Statement (5) does not assign the uniform distribution to the members of an exit set.

To prove (5) fix any prospective difference $\lambda$ modulo $\ell$. Choose positive integers $u,v$ with $b^u>\ell$, $b^{-v}\le\epsilon_b$. Enlarge the range of each integer to $[0,b^N)$ with $N=\lceil\log_b(2X)\rceil$. The paired digits at distinct positions are now independent and uniform. Select decreasing positions $h$ in the test range with spacing $u+v$, giving at least $c\log X$ disjoint blocks $[h-v,h+u)$ for fixed $c>0$ and all large $X$.

Expose the digits in decreasing order. Conditional on everything above a block, assign its upper $u$ digits of $x$ the value zero. The upper $u$ digits of $y$ can be chosen to make
$$
                       \lfloor y/b^h\rfloor-\lfloor x/b^h\rfloor
                                    \equiv\lambda\pmod\ell .
$$
Take the next $v$ digits of **both** integers to be zero. Whatever their unexposed digits, both lower remainders are below $\epsilon_b b^h$ and their quotients have the requested difference. The conditional probability is at least $p=b^{-2(u+v)}$. Thus the probability of no such block is at most $(1-p)^{c\log X}$. Sum over all $\ell$ fixed possibilities for $\lambda$ before imposing the phase relation, so no conditioning on the lower digits is being used. This proves (5). $\square$

For instance, it would suffice for uniqueness at all drifts on this label to establish the following condition for unbounded $a_*$ of the indicated residue. For arbitrarily large $X$, more than $C\log X$ of the tested $J$ have either a singleton $S_J$ or a distinct pair passing (4), with $C$ above the constant in Section 3. At least one of these sets must then be a singleton. The finite exit certificate gives the result for each smaller drift and arbitrary fixed starts by taking $X$ unbounded. We have not proved that the actual sets must supply such a pair.

The [integer checks](verify_linear_rows.py) include the common-domain rank drop, the phase correction and the digit assignments for (5).
