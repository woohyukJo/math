# Cyclotomic restrictions on phase identifications

Fix a sufficiently large base and a nonzero label of period $\ell$. Write $G=\mathbb Z/\ell\mathbb Z$ with indices increasing by one at each doubling. Use the common tile $T$ of [SharedColors](SharedColors.md), of cardinality $r=r^\dagger$, and the sequence $n\to\infty$ there. Thus $r$ bounds the number of permanent meeting classes on this label at every fixed drift. All local experiments and their parameters are as in that note.

The significance of using **color classes as well as the tile** is that one realized phase difference of a given prime-power order can eliminate an entire primary level. The other differences of the same order need not be realized.

## 1. The condition on orders

For a prime $\pi\mid\ell$ put $e_\pi=\nu_\pi(\ell)$, and let
$$
 I=\{(\pi,a):\pi\mid\ell,\ \pi\text{ prime},\ 1\le a\le e_\pi\},\qquad
 I(v)=\{(\pi,1+\nu_\pi(v)):\nu_\pi(v)<e_\pi\}\quad(v\ne0\text{ in }G).
$$
Use any integer representative for $v$. This set depends only on its additive order $\ell/\gcd(v,\ell)$.

**Theorem.** There exists $S\subseteq I$, independent of the experiment, such that
$$
 r=\prod_{(\pi,a)\in S}\pi,\qquad
                   I(x-y)\cap S\ne\varnothing
                         \quad(x\ne y\text{ in }T).                 \tag{1}
$$
For each fixed choice of the parameters, at all but $o(n)$ exponents $p\le n$ along the given sequence, every experiment at $p$ has one coloring as in SharedColors. At each origin every color class $E$ in this coloring satisfies
$$
                   I(x-y)\cap(I\setminus S)\ne\varnothing
                         \quad(x\ne y\text{ in }E).                 \tag{2}
$$
In particular a meeting of two representatives of one origin requires (2). The same test applies if equality of their colors is forced by the other origins, even without a known meeting of that pair.

For example, suppose a difference of additive order $\pi^j$ occurs in a local identification for a set of exponents $p$ of positive **lower** density. The difference and experiment may depend on $p$. Then
$$
                         (\pi,e_\pi-j+1)\notin S .                  \tag{3}
$$
Indeed $I(v)$ is then the singleton containing this level. If $a_\pi$ distinct powers of $\pi$ occur this way for each prime, then
$$
                 r\ \mid\ \ell\big/\prod_{\pi\mid\ell}\pi^{a_\pi}.
$$
Tests for different orders need not share a drift, origin or exponent. If all the prime powers dividing $\ell$ occur, the label has a single meeting class at every drift. A more general finite test eliminates a proposed $S$ if the union of experiments forcing some $I(v)\subseteq S$ occurs at a set of exponents of positive lower density.

For $\ell=12$ the three differences $6,3,4$ have orders $2,4,3$. These suffice under the stated frequency hypothesis. In contrast the tile $\{0,1\}$ is disjoint in its nonzero differences from all three and their negatives. Testing only the avoidance of the listed differences by $T$ would miss this conclusion.

## 2. Input from integer tilings

For $A\subseteq G$ use representatives in $[0,\ell)$ and put
$$
        P_A(X)=\sum_{x\in A}X^x,\qquad
        S(A)=\{(\pi,a)\in I:\Phi_{\pi^a}(X)\mid P_A(X)\},
$$
where $\Phi_d$ is the cyclotomic polynomial. At each origin of a compatible experiment, each color class $E$ satisfies $E\oplus(-T)=G$. At a primitive $\pi^a$-th root of unity the product of their masks is zero, so at least one of $E,T$ has that primary level. Reflection preserves the zeros. The different cyclotomic factors are relatively prime over $\mathbb Q$, monic over $\mathbb Z$, and $\Phi_{\pi^a}(1)=\pi$. Hence their products on each side divide its mask over $\mathbb Z$, and comparison at one with $|E|\,|T|=\ell$ proves
$$
                      S(T)=S,\qquad S(E)=I\setminus S
$$
with the cardinality in (1). For $T$ alone use any of its tiling complements.

We use the unrestricted necessity of the Coven–Meyerowitz condition (T2), proved by W. Hu, C. Li, C. Wang, E. Wang, J. Wu and F. Zhu, [Theorem 1.1, version of 22 December 2026](https://arxiv.org/html/2609.14026v2), and independently by J. Prajapati, [Theorem 1](https://arxiv.org/html/2609.22280v1). The latter has an [explicit Lean statement and proof](https://github.com/infinityscroll/coven-meyerowitz-t2/blob/73fca9d5f150db4f528f4776cc1eec7e99e93a9f/formal/FullCovenMeyerowitz.lean#L20-L30). In the form needed here, if one chooses any nonempty family of levels from $S(A)$ with distinct underlying primes, the cyclotomic polynomial at the product of those prime powers divides $P_A$. It applies separately to $A=T$ and $A=E$ because a cyclic tiling lifts to a tiling of the integers by extending its complement periodically. There is no restriction on the number of prime factors.

Consider the frequencies modulo one
$$
        \Lambda_A=\left\{\sum_{(\pi,a)\in S(A)} k_{\pi,a}/\pi^a:
                                      0\le k_{\pi,a}<\pi\right\}.
$$
Write $\mathrm e(t)=\exp(2\pi\mathrm i t)$, with the circle constant in this definition. A difference of two distinct choices has reduced denominator the product of the largest differing power at each prime where a digit differs. Thus there are $|A|$ distinct frequencies, and by (T2) the columns of the matrix $(\mathrm e(x\lambda))_{x\in A,\lambda\in\Lambda_A}$ are orthogonal. Their norms coincide. Since the matrix is square, the rows are orthogonal as well. For two distinct rows the inner product is
$$
       \prod_{(\pi,a)\in S(A)}
               \sum_{k=0}^{\pi-1}
                 \mathrm e(k(x-y)/\pi^a).
$$
A factor vanishes exactly for $\nu_\pi(x-y)=a-1$. This proves (1) and (2).

In particular reading the base-$\pi$ digit at place $a-1$ for every $(\pi,a)\in S(A)$ is a bijection onto the product of the indicated digit alphabets. For squarefree $\ell$ the phase set $T$ is a complete residue system modulo $r$ and every color class is one modulo $\ell/r$. For general $\ell$ the valuation restriction is stronger than that digit bijection alone.

## 3. A transfer between two origins

Write $\gamma_1,\gamma_2$ for the colors in phase order at two origins of one experiment. Each color occurs $\ell/r$ times at either origin. Suppose every representative at the first meets a specified one at the second, with index map $f:G\to G$. Then
$$
                     \gamma_1(i)=\gamma_2(f(i)).
$$
For every color $c$ the incoming multiplicities $n_y=|f^{-1}(y)|$ must satisfy
$$
                  \sum_{y:\gamma_2(y)=c}(n_y-1)=0 .                 \tag{4}
$$
Thus one can match the omitted indices of $f$ to its surplus copies, preserving colors. Each matched difference must obey (2). Failure of a perfect matching in this finite bipartite graph rules out the proposed $S$. With several initial origins feeding the same last origin, the equalities (4) all use the same $\gamma_2$.

A useful special case, up to rotations, is
$$
                   f(i)=i-\mathbf1_{i\in B}
$$
for some $B\subseteq G$. A single nonempty proper consecutive interval $B$ of length $d$ gives an omitted index at its right end and a doubled index just before its left end. They must have the same color. Therefore $I(d)$ must meet $I\setminus S$. The ordinary collision of the two inputs at the doubled index has difference one. The output restriction can detect a **different** order. For example at period eight and interval length two the input eliminates level $(2,1)$ and the output eliminates level $(2,2)$ if such transfers occur with the required frequency.

A further restriction follows from all translates of $T$. For every color $c$,
$$
    \sum_{i\in B\cap(T+j)}
       \big(\mathbf1_{\gamma_2(i-1)=c}-\mathbf1_{\gamma_2(i)=c}\big)=0
                                  \qquad(j\in G).                   \tag{5}
$$
Indeed both colorings use each color exactly once on the same translate. In particular, if a translate meets $B$ only in $i$, then $\gamma_2(i-1)=\gamma_2(i)$. Summing (5) gives the balance in (4). These tests constrain a whole deterministic transition. They need not identify every physical collision.

## 4. A short interval forces an entire constant string

Put $J_T=\#\{0\le a<\ell:P_T(\mathrm e(a/\ell))\ne0\}$. If $B$ is a consecutive interval of length $d\le J_T$, then at the second origin **all $d+1$ successive colors on $B$ and its immediate predecessor agree**. In particular this is impossible when
$$
                          \ell/r\le d\le J_T .                       \tag{6}
$$
One always has $J_T\ge\ell/r$: the sum of the squared mask values over the $\ell$ roots is $\ell r$, and each squared value is at most $r^2$.

To prove the claim, rotate the interval to $[0,d)$. For a given color form the polynomial of the differences in (5), restricted to these $d$ sites. Its degree is at most $d-1$. By multiplying (5) by a character of $j$ and summing, this polynomial vanishes at all $J_T$ roots where the mask is nonzero. Thus every coefficient is zero. Apply this to each color to obtain the constant string. A color occurs only $\ell/r$ times, proving (6). One may repeat the test for the complementary interval using the opposite unit shift and an overall rotation.

The digit bijection for a color class gives another bound. The differences $1,\ldots,d$ all occur in the constant string. Therefore for $r>1$ and $d\le J_T$,
$$
              d<\min\{v\ge1:v<\ell,\ I(v)\subseteq S\}.
$$
The set on the right is nonempty since each single selected level is realized by a difference of prime-power order in $G$.

See [TableRows](TableRows.md) for two origins with known phase indices at physical carries. The [finite checks](verify_cyclotomic_ranks.py) enumerate cyclic tilings, and [transfer checks](verify_shared_colors.py) test the color restrictions. The use of (T2) is external. No local Lean verification of these river arguments or unconditional supply of the required phase changes is claimed.
