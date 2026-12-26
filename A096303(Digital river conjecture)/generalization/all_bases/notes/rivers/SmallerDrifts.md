# A common set of separated starts for all smaller drifts in a progression

Let $b\ge2$, $D=b-1=2^\alpha m$, $m$ odd, $s=s_b$ and $T_e(x)=x+s(x)+e$. We use nonnegative integer starts with $x+e>0$ and allow unequal step counts at a meeting. Assume a doubling label $\mathcal R$ of $x+e\bmod m$ has $q$ pairwise nonmeeting orbits at some fixed drift $e\ge0$.

**Theorem.** Fix any positive $a_*>e$ and set $P=b^h$, $H=Dh$. In all sufficiently large bases there is a set of heights $h$ of positive lower density for which the following holds. There are $q$ distinct nonnegative integers below $C m P$, with $C$ absolute, which have label $\mathcal R$ and stay pairwise disjoint for at least $b^{\lfloor P/D\rfloor}$ steps **at every drift**
$$
              a_*+1\le d\le P-H-40D,\qquad
                         d\equiv a_*+1\pmod D . \tag{1}
$$
The starts are chosen once and include the same pair for all the small fixed drifts in this progression as well as those near $P$. In any base, at **every** sufficiently large height, the assertion holds with the input bound
$$
              O_b\big(P h^{57D}\log(2+h)\big) . \tag{2}
$$
The drift residue can be prescribed by choosing $a_*$. The similarity of size of the largest drift and the input bound in the large-base assertion is important. [CommonPair](CommonPair.md) treats a shorter progression near its upper end.

We prove a more precise tradeoff allowing an arbitrary subset of test drifts. The proof neither requires the conjecture to fail nor asserts that a pair failing these tests exists unconditionally. It gives a necessary condition when $q\ge2$.

## 1. A single starting rank for each drift

In [NaturalRanks](NaturalRanks.md) use the indicated label. There are positive integers $r_h$ for which each of the following options is available.

* For every fixed base and every sufficiently large $h$ take
$$
     d_0=P-H-30D,\qquad u=2h+2,\qquad
     r_h=R(d_0,u)\ll_b h^{57D}\log(2+h).
$$
Indeed [SparseClocks, Sections 2–3](SparseClocks.md) gives the bound on the image of its first $bP$ steps, all below $b^u$, from the full natural domain.
* For every sufficiently large base, on each nonzero label take the test $(d_0,u)=(d_q,2h+2)$ of [LinearExits, (3)](LinearExits.md), choosing the length there that minimizes the rank. Here the subscript of $d_q$ denotes the number of intervening blocks, unrelated to the number of disjoint orbits. The upper mean of $r_h$ over $h$ is $O(\ell/\omega^2)$ by Section 1 there. On the zero label one can take the test of [ZeroExit](ZeroExit.md) with $u=2h+3$, of rank one. By the summation of LinearExits one may therefore take $\sum_{\mathcal R} r_h\le C_0 m$ at a set of heights of lower density at least $1/2$ for an absolute $C_0$. The auxiliary tests can differ across the labels.

All tests satisfy $P-H-31D\le d_0\le P-H$ and $d_0+Du\le P+H+3D$. For any test drift $d$ in (1), put $a=d-1$ and
$$
        k_0=\left\lceil\frac{P+H+4D-a}{D}\right\rceil,\qquad
                          L=P^2 .
$$
The first exit at $b^{k_0}$ from the domain below $L$ of the label at drift $a$ has rank at most $r_h$. Indeed $1\le d_0-a\le D(k_0-u)$. Choose a prefix of length $k_0-u$ with this digit sum and a nonzero last digit, using leading zeros if needed. The domain lies below $b^u$ and every earlier jump is at most $a+Dk_0=O_b(P)<b^u$. Thus every start traverses the width-$b^u$ block with that prefix. It enters at an offset below $d_0+Du$ since the preceding prefix has weight one less. The label is correct at the local drift $d_0$. The rank assertion follows by continuation.

## 2. The exception budget

Choose any list $\mathcal D$ of drifts in (1). Take indices $J$ in
$$
             P+H+4D\le J\le P^2-2D,\qquad J\equiv a_*\pmod D .
$$
Use the **same** set of starts
$$
                     S_J=A(a_*,(J-a_*)/D)
$$
for all tests at that index. It lies below $J$ and has the label at each of the drifts $d$ in (1). Its size is at least $q$ for all sufficiently large $h$ by [ExitCertificate](ExitCertificate.md), since $a_*>e$ is fixed and the width grows. We claim that, except at most
$$
                               (r_h-q)|\mathcal D| \tag{3}
$$
indices, all distinct members of $S_J$ stay pairwise disjoint at every $d\in\mathcal D$ through their respective first exits at $b^{(J-d+1)/D}$.

For fixed $d$ take $k=(J-a)/D\ge k_0$. The rank $R_k^L$ of the exit at drift $a$ and exponent $k$ on the domain below $L$ is nonincreasing in $k$, by continuation. It starts at most at $r_h$. It remains at least $q$ through the last tested $k+1$, since $a+D(k+1)\le L$ and the natural test covers the original $q$ starts by ExitCertificate. This use is uniform over $a\ge a_*>e$, since even the factor $b^k$ in the coverage bound tends uniformly to infinity.

The exit image at $(a,k)$ on this domain contains $S_J$. If $a>a_*$, the last subblock of width $b^k$ in the test producing $S_J$ has prefix of weight $a-a_*$ and all the earlier steps are at most $J<b^k$. Its entry offsets lie below $J\le L$. For $a=a_*$ inclusion follows by restriction. At $R_k^L=R_{k+1}^L$ the second child of the larger block acts injectively on the first child's whole image. Its local drift is $d$. This gives the desired disjointness, as in [ExitDigits, Section 2](ExitDigits.md). Every failure costs a strict drop. Summing the bounds gives (3). In fact, at a failed test one may charge the entire decrease in size of the image of $S_J$ under the second child.

## 3. Choosing the common inputs

Take $\mathcal D$ to be the full progression (1), so $|\mathcal D|\le1+P/D$. The interval
$$
                          3P\le J\le(6+3r_h)P
$$
is in range for large $h$ and contains more than $(r_h-q)|\mathcal D|$ eligible integers. Choose one for which Section 2 gives disjointness. At every test, $k\ge2P/D$ and the step bound below $b^k$ is $J+1$. Since $J+(J+1)b^{\lfloor P/D\rfloor}<b^k$, even the specified number of steps fits. Any $q$ members of $S_J$ prove the theorem. $\square$

Two variants illustrate the choice of indices.

1. On the heights with $r_h=O(m)$ take all eligible $J$ in $[2P,3P]$ and any $o_b(P)$ test drifts. At all but $o_b(P)$ such $J$ disjointness holds for the whole list. One may also prescribe a progression from $a_*+1$ through $cP/m$ for an absolute sufficiently small $c>0$ and still keep at least half the eligible $J$.
2. In every base one can replace the list in the preceding variant by all eligible drifts through $P/h^{57D+2}$ and obtain disjointness for a proportion tending to one of the eligible $J$. In both variants the disjointness is through the indicated first exits, so in particular through $b^{\lfloor P/(2D)\rfloor}$ steps.

A positive result sufficient for the unrestricted conjecture at a fixed base would be that every distinct pair in the range (2) with this label at $a_*+1$ meets under at least one of (1) by the stated time, for arbitrarily large $h$ and unbounded fixed choices of $a_*$. In the large-base version with linear input bound one needs the test on heights supplied by Section 1, for example on a density-one set. No such assertion about arbitrary pairs is assumed.

The [finite checks](verify_drift_tests.py) verify the shared-domain argument and the stronger sum of rank decreases on finite ranges. A different use of the same exception budget, for a sparse sequence of boundaries, is in [LeadGraph](LeadGraph.md).
