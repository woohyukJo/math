# If the number of classes attains the period

Let $b\ge2$, $D=b-1=2^\alpha m$ with $m$ odd. Fix a nonzero doubling label $\mathcal R$ of length $\ell$. Write $T_d(x)=x+s_b(x)+d$ and consider its permitted starts on this label, so $x+d\bmod m\in\mathcal R$. Use $N_d$ for the number of permanent meeting classes on the label, $A(d,k),R(d,k)$ for the natural exit set and rank of [NaturalRanks](NaturalRanks.md), and $\mathcal B_{d,k}$ for the first offsets at $b^k$ from every such start below $b^{k-1}$.

We assume just one upper bound at first. For some positive integer $r$ and $0<\gamma<1$,
$$
           |\mathcal B_{d,k}|\le r\qquad
                  (k\ge k_0,\ 1\le d\le k^\gamma).                  \tag{1}
$$
Suppose for some fixed $e\ge0$ we have $r$ permanently disjoint paths. We call this saturation. All the conclusions of Sections 1–2 apply at a fixed base, including bounded-rank settings other than $r=\ell$.

For $r=\ell$ one can use (1) on the growing range in [LogarithmicCount](LogarithmicCount.md). Section 3 also deduces (1) from any positive lower density of natural early-table coverage. In particular both conditions used for the small representatives in Section 4 are available on **every bounded period** in all sufficiently large bases by [SimultaneousCoverage](SimultaneousCoverage.md).

## 1. Permanent partitions at every larger drift

**Theorem.** There is a common $k_1$ such that for every $k\ge k_1$ and $e<d\le k^\gamma$,
$$
              R(d,k)=|\mathcal B_{d,k}|=N_d=r .
$$
On $0\le x,y<b^{k-1}$ membership in the same permanent class at $d$ is equivalent to equality of the first offsets at $b^k$. In particular, **all** $d>e$ have exactly $r$ permanent classes.

Fix representatives of the $r$ disjoint paths at $e$. For all sufficiently large $k$ the natural domain $[0,d+Dk)$ lies below $b^{k-1}$. By [ExitCertificate, Section 1](ExitCertificate.md), its rank is at least $r$. Indeed each representative, being below $b^k$, reaches the block in the certificate at an offset in the natural domain. Distinct representatives must give different exits. This argument is uniform for $d>e$ because the position of the block is at least $b^k$. Thus both finite ranks are $r$ and the two images coincide.

The original representatives at $e$ served to bound ranks. To check persistence at $d$, fix $d,k$ as above. The domain below $b^{k-1}$ already contains the **next** natural domain $[0,d+D(k+1))$ if $k_1$ is large enough. Hence the map from the former domain to offsets at $b^{k+1}$ has rank $r$ as well. It factors through the first offsets at $b^k$ by continuation, so those offsets remain distinct. Apply this at every later exponent, since $d$ continues to satisfy the bound in (1). Any meeting would give equal offsets at all sufficiently high powers. This proves the class assertion on the original domain. Taking the union over all larger domains proves the formula for $N_d$. The same finite upper bound $r$ holds for $N_e$ when $e>0$ by (1), and for $e=0$ by the certificate at a larger drift.

## 2. An exact common set of representatives

For all sufficiently large $J$, simultaneously for every representation
$$
            J=a+Dk,\qquad e<a\le k^\gamma,
$$
the set $A(a,k)$ is the same $r$-element set $S_J$. For every $d>e+1$ with
$$
       d\equiv J+1\pmod D,\qquad k=(J+1-d)/D,\qquad d\le k^\gamma,
$$
the elements of $S_J$ lie in different **permanent** classes at $d$. In particular there is no exceptional set of $J$ in this conclusion.

For the common-set assertion, at a larger exponent with the same $J$ the last subblock of the smaller exponent has the larger drift. Its prefix consists of maximal digits. The earlier jumps are at most $J$, so the entry is in the natural domain there. This is the usual inclusion of [ExitDigits](ExitDigits.md), an equality by Section 1. For large $J$ all possible exponents in this argument exceed $k_1$ since $J\le k^\gamma+Dk$. There is at least one representation by taking a fixed small compatible drift above $e$ in each residue.

Use the first two children of width $b^k$ in the block of drift $d-1$ at exponent $k+1$. The first child's full image on starts below $b^{k-1}$ is $S_J$ by Section 1. Those starts have $r$ different offsets through the parent, since they include its natural domain. Thus the second child, at drift $d$, acts injectively on $S_J$ through its exit. All of $S_J$ lies below $b^{k-1}$ and has the required label at $d$. Section 1 at this drift gives permanence.

Here is also a translation statement. Take $a>e$, $U\ge1$ and put $d=a+s_b(U)$. Suppose $k\ge k_1$, $d\le k^\gamma$ and $a+D(k+\mathrm{length}_b U)<b^{k-1}$. On the interval $[0,b^{k-1})$ we have
$$
                       x\sim_d y
                 \quad\Longleftrightarrow\quad
              U b^k+x\sim_a U b^k+y ,                              \tag{2}
$$
where $\sim$ denotes a meeting at any time. Indeed the first offsets at $b^k$ in the local rule classify the starts on the left by Section 1. Equal offsets therefore give the same translated class on the right. All $r$ classes at $a$ have representatives below $b^{k-1}$ by Section 1. Each reaches the indicated translated block at an offset strictly below $b^{k-1}$ by the digit length bound on the last jump. Thus all $r$ translated classes occur, proving the reverse implication. This argument does not require $U$ to end in a nonzero digit. The length restriction controls jumps across long carries on the way into the block.

## 3. Coverage implies an eventual upper rank

Suppose that a fixed table of at most $\ell$ points at coefficient $A$ covers the **natural inputs** as in [RankIntervals, Section 2](RankIntervals.md) on a set of heights $h$ of lower density $\lambda_*>0$. There is no saturation assumption in this section. Then (1) holds with $r=\ell$ for **every** $0<\gamma<\lambda_*$. The interpretation of coverage is important here. It includes all compatible positive drifts through $b^h/2$.

First take $\gamma<\gamma_1<\gamma_2<\lambda_*$, and choose $\gamma_3<1$ with $\gamma_3\lambda_*>\gamma_2$. For every sufficiently large $k$ there is a covered height in
$$
                   [\gamma_2\log_b k,\gamma_3\log_b k] .
$$
This follows by subtracting the entire initial interval below the first endpoint from the lower bound at the second. At that height set $P=b^h$, take $a$ within $D$ below $P/3$ in the residue $1-A\bmod D$, and put $j=(P+Dh-A-a)/D$. The rank $R(a,j)$ is at most $\ell$ by coverage. For every $1\le d\le k^{\gamma_1}$ we have
$$
                j+a-d\le k\le\psi^{a-d}(j),
               \qquad \psi(v)=v+\lfloor(b^v+1)/D\rfloor .
$$
In fact $a,j\asymp_b P$, $P=o(k)$, $k^{\gamma_1}=o(P)$ and already $b^j> Dk$ eventually. Thus [NaturalRanks, (1)](NaturalRanks.md) gives $R(d,k)\le\ell$. The first child of exponent $k-1$ at any drift $0\le d\le k^\gamma$ sends all inputs below $b^{k-1}$ to the natural domain at drift $d+1$. There $d+1\le(k-1)^{\gamma_1}$ eventually. This proves (1) by continuation and bounds $N_d\le\ell$ at every drift.

## 4. Reduction to a small set of starts

Use a covered early table with exactly $\ell$ phases, one per point as in RankIntervals. Assume $N_e=\ell$ for some $e$. At every sufficiently large covered height and $J=b^h+Dh-A$, Section 2 gives an $S_J$ having **all** $\ell$ distinct phases at drift $2-A$ modulo $m$. Indeed for a fixed compatible $a>e$ the natural image is contained in the $\ell$ first offsets of the table and has size $\ell$. These offsets are
$$
                            Dh+O_b(\log(2+h))                         \tag{3}
$$
with constants allowed to depend on the fixed table, by [LeadGraph, Section 3](LeadGraph.md).

Now use **any** family of unbounded drifts $d\equiv 2-A\bmod D$ with the following local property. There is an integer $W(d)$ with $W(d)/\log d\to\infty$ such that, at drift $d$, starts in $[0,W(d)]$ of the label with equal phase meet. This property need only concern pairs of the same phase. Write
$$
                    Z_d=\{x:0\le x<m,\ x+d\bmod m\in\mathcal R\}.
$$
Then for every sufficiently large $d$ in the family the $\ell$ elements of $Z_d$ represent **all** permanent classes at $d$, with no two of them meeting. In particular on $[0,W(d)]$ the phase equality test is necessary as well as sufficient for an eventual meeting.

To prove this take $X=\lfloor W(d)/(3D)\rfloor$. There is a covered $h$ between $\lambda_* X/3$ and $X$ for every sufficiently large $d$. The offsets (3) are below $W(d)$. In Section 2 we have $d\le k^\gamma$ since $k=(J+1-d)/D\asymp_b b^h$ and $h/\log d\to\infty$. Thus these offsets are permanently separate at $d$. Each meets its representative in $Z_d$ by the local property. This proves the assertion.

There are two concrete choices for the test family.

* [PowerDrift](PowerDrift.md) supplies such a drift in every interval $[J,2J)$ for large $J$, in the prescribed residue and with $W(d)$ at least a fixed positive power of $d$ up to a constant factor.
* When the coefficient $a'=A+D-1$ is allowed in [LinearRows](LinearRows.md), use **all**
$$
                d_p=b^p-Dp-a',\qquad p\ \text{sufficiently large}.   \tag{4}
$$
  This has the prescribed residue. Take $W(d_p)$ a fixed positive fraction of $b^p$ as in that theorem. In fact on the full row intervals there, with assigned rows $i,i'$, we obtain the equivalence
$$
                x\sim_{d_p}y\quad\Longleftrightarrow\quad
                     2^{-i}(x+d_p)=2^{-i'}(y+d_p)\pmod m .          \tag{5}
$$
  Each input reaches the same point as the row-zero representative of its corrected phase. The representatives are permanently distinct by the preceding argument. This gives necessity in (5) even if either step count may be arbitrarily large.

The second choice is valid for $A=C,\ldots,C+S$ on the period range (2) of [SimultaneousCoverage](SimultaneousCoverage.md). Indeed $a'/b\ge5/6-o(1)$, so the high-phase occurrence condition holds. Also $2-U-a'/b=\omega-o(1/L^2)$ where the error has absolute value $o(1/L^2)$, and on these periods $\omega\gg\ell^{-2}\gg L^{-1}$. Here $L=\log b$. Thus (3) of LinearRows holds.

## 5. A dichotomy for the cycle of length two

For all sufficiently large bases having this label, the following are equivalent.

1. At every nonnegative drift all permitted starts of this label meet.
2. For unbounded $p$, at some $A\in[C,C+S]$ in (4), the two starts in $Z_{d_p}$ meet at $d_p$.
3. For unbounded $d$ among the PowerDrift choices of Section 4 at $A=C$, the two starts in $Z_d$ meet at $d$.

Indeed the first assertion gives both others. If it fails, the count at some drift is at least two and by Section 3 exactly two. Section 4 applies at every one of the finitely many tables simultaneously and rules out both other assertions. This is an infinite criterion. Finding a single finite example at one drift does not suffice. In the negative alternative every sufficiently large drift has two permanent classes and the two explicitly specified starts remain separate throughout each of these families.

The [checks](verify_saturation.py) compare actual exit partitions, inclusions and representative changes on finite domains. They use no assumption that a nontrivial permanent splitting exists.
