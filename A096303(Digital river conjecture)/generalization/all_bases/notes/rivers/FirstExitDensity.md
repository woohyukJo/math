# The least number of distinct first exits just beyond a cutoff

Fix $b\ge2$, $D=b-1=2^\alpha m$ with $m$ odd, $F(x)=x+s_b(x)$ and $T_e(x)=F(x)+e$ for an integer $e\ge0$. For all allowed starts $0\le x\le N$ with $x+e>0$ consider the first position **strictly greater than** $N$ on each trajectory. Write $A_e(N)$ for the number of distinct such positions and $A_{e,\mathcal R}(N)$ for the count on a doubling label $\mathcal R$ modulo $m$. The label of a point $x$ is that of $x+e$. Let
$$
   \mathcal I=\{F(x): x\ge0\},\qquad
   \rho_b=\lim_{Y\to\infty}\frac{|\mathcal I\cap[0,Y)|}{Y}.
$$
This is the density of generated numbers. Its complement is the density of self-numbers.

**Theorem.** With $t=\log_b^*X$ as in [CutoffMaximum](CutoffMaximum.md), for any fixed drift $e$ and $X\to\infty$,
$$
 \boxed{\begin{split}
     \min_{N\ge X} A_e(N)&=\rho_b\,t+O_{b,e}\big(\log^2(2+t)\big),\\
     \min_{N\ge X} A_{e,\mathcal R}(N)
        &=\frac{|\mathcal R|}{m}\rho_b\,t
                                     +O_{b,e}\big(\log^2(2+t)\big).
 \end{split}}                                                      \tag{1}
$$
All the upper bounds are attained to the indicated precision on the same sequence of cutoffs. In particular $A_e(N)$ tends to infinity in every fixed base, even on each individual label. This is compatible with one meeting class per label. The count uses starts **all the way up to** the cutoff. For instance a bound on exits at $b^k$ from starts below $b^{k-1}$ does not bound this count at $N=b^k-1$.

At zero drift there are three distinct operations. Count components before $N$ is exceeded, count their images one step beyond $N$, or allow arbitrarily many further steps. The first count has lower envelope $t+O_b(1)$ by CutoffMaximum. The second has the factor $\rho_b$ in (1). Only the third concerns permanent meeting classes.

## 1. Computing the density

[Guaraldo, *On the Density of the Image Sets of Certain Arithmetic Functions II*, (1.2)](https://www.fq.math.ca/Scanned/16-5/guaraldo.pdf#page=2) gives the adjacent-block formula for this density. Here is its specialization, using the digit complement to compute each overlap from a small interval. The [December 2026 calculation by Sulaiman](https://nihalsulaiman.com/n-prime/kaprekar/) reports bounds using carries and reveals the difference between the decimal self-number density and $22/225$. We give a short independently checkable precision bound.

Write $I_a=F([0,b^a))$, taking integer arguments only, and let
$$
         c_a=\#\{(u,v)\in\mathcal I^2:u+v=Da-2\}.
$$
The pairs are ordered, with no multiplicity for different generators of an integer. Then
$$
 \begin{gathered}
        |I_{a+1}|=b|I_a|-D c_a,\qquad |I_0|=1,\\
       0\le (1-\rho_b)-D\sum_{a=1}^r\frac{c_a}{b^{a+1}}
                \le \frac{D(r+1)+1}{b^{r+1}}\qquad(r\ge1).          \tag{2}
 \end{gathered}
$$
Indeed writing $B=b^a$, the $b$ images of the children are $j(B+1)+I_a$, $0\le j<b$. Only neighboring children can overlap since $\max I_a=B-1+Da<2(B+1)$. By
$$
                 F(B-1-x)=B-1+Da-F(x)
$$
the overlap of $I_a$ and $B+1+I_a$ has exactly $c_a$ elements. All values needed for this count are below $B$ and hence have their generators below $B$. The case $a=0$ has zero overlap. Divide the recurrence by $b^{a+1}$ and use $0\le c_a\le Da$ to sum the tail. The existence of the full density also follows from Section 2.

For example the integer calculation in [verify_first_exit_density.py](verify_first_exit_density.py) gives
$$
 \begin{split}
        0.09777777778805777777945557777799417577
                        &<1-\rho_{10}\\
                        &<0.09777777778805777777945557777799417578.
 \end{split}
$$
At odd $b$ the density $\rho_b$ is $1/2$ since $F$ takes only even values, begins at zero, is unbounded, and increases by at most two on a single step. The same step bound gives $\rho_b\ge1/2$ for every base.

## 2. Estimates on input and output intervals

For each $a$ and residue $r\bmod m$,
$$
             |I_a\cap(r+m\mathbb Z)|=\rho_b b^a/m+O_b(1+a).         \tag{3}
$$
Indeed let $V_a(r)$ be this count and subtract its mean $|I_a|/m$. In the child recursion the translated argument is $r-2j\bmod m$ since $b^a+1\equiv2$. Over $0\le j<b$ the first $D$ terms run uniformly over all residues, leaving one term with argument $r$. Thus the difference from the mean changes by at most $D c_a$ a priori. In fact the subtracted overlaps are **exactly** equidistributed: each of the $D$ neighboring pairs is a translate of the first overlap by $j(B+1)$, $0\le j<D$. Therefore the difference is unchanged and equals $\mathbf1_{r=0}-1/m$ at every order. Equation (2) gives (3).

For an input interval of $J$ successive nonnegative integers the number of different outputs in residue $r$ is at most
$$
                      \rho_b J/m+O_b(\log^2(2+J)).                  \tag{4}
$$
Partition it into maximal aligned blocks of lengths $b^a$. There are at most $2(b-1)$ at each order, all with $a\le\log_b J$. Adding a prefix translates the entire image of a block, so summing (3) proves (4). In particular (4) requires no restriction on how far the input interval lies from zero.

On an **output** interval $[l,l+J)$ inside $[0,b^a)$ the number of members of $\mathcal I$ in any given residue is
$$
                         \rho_b J/m+O_b((1+a)^2).                   \tag{5}
$$
For an upper bound, any generator lies in $[l-Da,l+J)$ since it is below $b^a$ and has digit sum at most $Da$. Apply (4) after clipping at zero. For the lower bound take the inputs in $[l,l+J-Da)$ if nonempty and partition them as above. Their outputs all fit. Discard from each block the outputs outside its own input interval. At most $Da$ values are discarded per block, and the retained parts are disjoint, proving (5). The same lower estimate holds if the permitted local inputs are truncated at a number at least $l+J-1$. Equation (5) on a prefix proves that $\rho_b$ in (2) is indeed the full density.

## 3. What must appear above a cut

Write $G(N)=\max_{0\le x\le N}F(x)$ and $J=G(N)+e-N$. For $N\ge1$ the set of first positions beyond $N$ is precisely
$$
                          (e+F([0,N]))\cap(N,N+J].
$$
Every last vertex is itself an allowed start and conversely supplies its next position. If $e=0$ the excluded input zero does not contribute.

We claim that each residue $r\bmod m$ has at least
$$
                      \rho_b J/m-O_b(\log^2(2+J))                    \tag{6}
$$
different first positions. The issue is that the input has been cut off at $N$. Choose $B=b^a$ least with $B\ge\max(2,J)$, and $x_*\le N$ attaining $G(N)$. Use the blocks in the prefix of inputs through $x_*$. Their first images are $z_q=e+qB+s_b(q)$, with
$$
                             z_{q+1}-z_q\le B+1 .
$$
First suppose one such block starts with $z_q>N$. Take the first one. Its part of the required output interval from $z_q$ through $N+J$ has length at most $B$ and begins at local output zero. If the block is complete, (5) after translation gives the lower estimate for this part. If truncated at $x_*=qB+y$, one has $N+J=z_q+F(y)\le z_q+y+Da$. Discard at most $Da$ positions at the upper end to apply the same estimate with the permitted local inputs.

If $q>0$, the preceding block is complete and $z_{q-1}\le N$. The remaining output interval from $N+1$ through $z_q-1$ lies between $z_{q-1}$ and $z_{q-1}+B$. Discard at most one last integer to apply (5) within that block. For $q=0$ there may be output positions below $e$; this case is immaterial for $N\ge e$, the range in which we assert (6).

If no block starts above $N$, use the one containing $x_*$. It starts at $z_q\le N$ and supplies (5) over the required interval after discarding at most $Da$ positions at the upper end as above. These cases prove (6) for $N\ge e$. No monotonicity of the individual images $F(x)$ is assumed.

## 4. Taking the lower envelope

By [SparseBoundary, (3)](SparseBoundary.md) we have $J\ge t+e-O_b(1)$ for $N\ge X$. Formula (6) therefore gives the lower bound in (1), using that the linear main term minus a fixed multiple of $\log^2(2+J)$ is eventually increasing. For a label, the admissible output residues are exactly $\mathcal R-e$ because doubling permutes the cycle and preserves its complement modulo $m$.

For the upper bound choose $N=e+L_k$ where $L_k$ is from (1) of CutoffMaximum and $k$ is least with $L_k\ge X$. Then $k=t+O_b(1)$. All last vertices are the final $k+e$ consecutive inputs, so (4) applies to their image, with the translation by $e$ rotating the residues. Summing over the desired residues proves (1). $\square$

The integer checks compare the overlap formula and equidistribution with direct enumeration. They also test the two translated blocks in (6) and the decimal bounds. The asymptotic results do not require sampling an initial segment of a river.
