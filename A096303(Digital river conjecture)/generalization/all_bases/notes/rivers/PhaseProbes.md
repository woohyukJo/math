# Which modular observations can retain the colors of a phase?

Use $G=\mathbb Z/\ell\mathbb Z$, the common tile $T$ of rank $r=r^\dagger$ and its primary levels $S$ from [SharedColors](SharedColors.md) and [CyclotomicRanks](CyclotomicRanks.md). In any compatible experiment fix an origin and let $\gamma$ be its coloring. Every color class is a tiling complement of $-T$. The index $x$ below is the number of doublings from a fixed phase in its cycle.

## 1. A sharp fraction at each modulus

For a divisor $d\mid\ell$ write
$$
  r_d=\prod_{\substack{(q,a)\in S\\q^a\mid d}}q,\qquad
  D_T=\operatorname{lcm}\{q^a:(q,a)\in S\},
$$
with empty values one. Thus $r\mid D_T\mid\ell$. For any predictor $f$ of the color from $x\bmod d$,
$$
 \boxed{\quad
     \#\{x\in G:\gamma(x)=f(x\bmod d)\}
                       \le \ell\,r_d/r .
 \quad}                                                            \tag{1}
$$
The same fraction holds separately inside each residue modulo $d$. Consequently an agreement on **more than half** of the indices requires $D_T\mid d$. The size of the color alphabet alone would give only $r\le d$ for exact reconstruction.

To prove this, put $I=\{(q,a):q\text{ prime},\,1\le a\le\nu_q(\ell)\}$. By the complementary digit bijection from (T2), a member of a fixed color class is uniquely specified by the digits at $I\setminus S$, in the respective prime bases. In a residue modulo $d$ the digits for $q^a\mid d$ are already fixed. The number of possible indices of that color there is at most
$$
         \prod_{\substack{(q,a)\in I\setminus S\\ q^a\nmid d}}q
                          =\frac{\ell}{d}\frac{r_d}{r}.
$$
There are $\ell/d$ indices in this residue, proving (1). In particular, a subset of one residue all known to meet must obey the same bound.

The fraction cannot be lowered using just the primary levels. Take the tile with independent selected digits and all other digits zero in the Chinese remainder coordinates. Color each index by its selected digits. For any translate of the tile, if two elements differ, at some prime their first differing digit is selected, and translation preserves its position. Thus the coloring is compatible. Guessing zero at the selected digits not seen modulo $d$ attains (1). For example at $\ell=8$ with just the level $(2,3)$ selected there are two colors, but even an observation modulo four cannot recover either color on more than half of all inputs using a single prediction per residue.

**Application to transfers.** Suppose for a set of indices $x$ with proportion $\rho$ the representative at the specified origin reaches another representative whose identity is a function of $x\bmod d$. Use its color as the prediction, assigning arbitrary values wherever needed. Then $\rho\le r_d/r$. In particular if an actual index transfer agrees on more than half the indices with $x\mapsto a x+c\bmod\ell$ at a fixed destination origin, then
$$
                         D_T\mid\ell/\gcd(a,\ell).                  \tag{2}
$$
A result for a positive lower density of exponents suffices, by SharedColors. Multiple required divisibilities can be intersected. The implication is useful for partially known transfers, and does not assume a linear action of the digit-sum map.

## 2. The tensor of several observations

For each site $j$ in a finite nonempty set $J$ take a divisor $d_j\mid\ell$ and a fixed shift $c_j$. Record $x+c_j\bmod d_j$ at that site and let $\mathcal C$ be the set of distinct tuples obtained. Its indicator tensor has one basis term per distinct tuple, including when several $x$ have the same tuple. Write
$$
            d_U=\operatorname{lcm}_{j\in U}d_j,\qquad
                    J_{q,a}=\{j:q^a\mid d_j\}.
$$
The tuple is an affine translate of a subgroup of $\prod_j\mathbb Z/d_j\mathbb Z$. At a cut into two parts $U,V$, the matrix rank over any field is
$$
                 \frac{d_U d_V}{d_J}=\gcd(d_U,d_V).                \tag{3}
$$
This is the abelian-code cut formula in [OpenAI, Arithmetic tensor geometry, Appendix A, 11 December 2026](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L6991-L7044): the two projections have sizes $d_U,d_V$ and the subgroup size is $d_J$. It also follows by elementary row and column permutations. After undoing the shifts, group the consistent observations on either side by their common residue modulo $\gcd(d_U,d_V)$. The matrix consists of that many disjoint nonzero all-one blocks, with possible extra zero rows and columns.

For sites placed at points $z_j$ of Euclidean space, let $W(J')$ be the normalized mean width of the convex hull of the sites in $J'$, zero for the empty set or a singleton, with a segment assigned its length. The geometric functional in that theorem has value
$$
                    \sum_{(q,a)\in I} W(J_{q,a})\log_2 q .         \tag{4}
$$
Indeed (3) contributes a factor $q$ for a level exactly when the sites of $J_{q,a}$ meet both sides of the cut. Insert its logarithm into the Gaussian cut integral and sum the separate width integrals. Equivalently the Chinese remainder coordinates followed by the individual prime digits separate the tensor into a product of independent shared indices.

If the observations on either side of a cut separately predict the **same** compatible coloring with agreement exceeding one half on each side, then both $d_U,d_V$ are multiples of $D_T$ by (1). In particular the cut rank is divisible by $D_T$. If the two groups of sites are at distance at least $s$ from each other, (4) is at least $s\log_2 D_T$, since the set of sites for every level dividing $D_T$ contains a segment of length at least $s$. These conclusions use the highest selected power of each prime and all lower levels, even when some lower levels are absent from $S$.

## 3. What can and cannot give a loss

A list of pure rotations $x\mapsto x+c_j$ has $d_j=\ell$ everywhere. Every nontrivial cut has rank $\ell$, and (4) is $W(J)\log_2\ell$. Synchronized steps alone therefore retain the entire index. Restricting to a subset on which every observation is injective still gives the diagonal tensor of the size of that subset after relabeling. Also all nonzero invariant factors of the integer matrix in (3) are one, by the block description. The local losses in the two-site Smith form computation of the [14 December simultaneous comparison](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L215-L277) vanish on such matrices.

Thus (1)–(2) need actual identifications or an observed loss of modular information. Merely allowing independent iteration counts does not supply a transfer with nonunit slope. The tensor formula is used from the authors' preprint. The general tensor bounds are outside the listed Lean scope for [family 382](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/382.md#L24) and the comparison is outside [family 385](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/385.md#L14). Statements (1)–(3) above have separate finite proofs here using the integer tiling input for (1).

The [checks](verify_phase_probes.py) test the bound and equality on finite colorings, as well as (3) across different fields.
