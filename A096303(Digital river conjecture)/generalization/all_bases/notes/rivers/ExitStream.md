# Reading meeting classes from maps between consecutive powers

For $b\ge2$ put $D=b-1=2^\alpha m$ with $m$ odd. Use $s=s_b$, $F(x)=x+s(x)$ and $T_e=F+e$ for fixed $e\ge0$, restricting to nonnegative $x$ with $x+e>0$. Write $\lambda(x)$ for the doubling cycle of $x+e\bmod m$.

There is a computable sequence of finite maps between consecutive levels, with the following properties.

* Two given starts meet, with unequal times allowed, exactly when their level positions eventually agree.
* In every sufficiently large base, for all sufficiently large levels, the number of positions is at most $C m$ for an **absolute** $C$. At level $k$ this holds uniformly for $0\le e\le\sqrt k$. The levels include all starts below $b^{k-1}$, even when some of the positions will only merge later.
* After numbering the positions at every level, one can detect the assertion of one class per label by a procedure with bounded working memory on this sequence of maps. Its condition is that it reports success **infinitely often**. Computing the sequence itself uses growing tables.

We give the construction, the exact quantifiers and some qualifications concerning decidability.

## 1. The maps

Write $E_k(x)$ for the first value at least $b^k$ on the orbit from $x$, minus $b^k$. Use zero steps if $x\ge b^k$. At level $k\ge2$ keep
$$
       V_k=\{E_k(x):0\le x<b^{k-1},\ x+e>0\},\qquad
                 L(v)=\text{cycle of }v+1+e\bmod m .
$$
The label of $E_k(x)$ is $\lambda(x)$. Define
$$
                        g_k(v)=E_{k+1}(b^k+v) . \tag{1}
$$
This belongs to $V_{k+1}$ since every representative of $v$ is below $b^k$. For $i\le j$ write $g_{i,j}$ for the product from level $i$ to level $j$, in chronological order, with the identity for $i=j$. Then
$$
                    E_j(x)=g_{i,j}(E_i(x))\qquad(x<b^{i-1}). \tag{2}
$$
This is just continuation from the first crossing. It also holds if one step crosses more than one boundary. In particular any meeting implies equal images at every boundary above the meeting, and an equal image is a common visit. The size bound is [LinearExits, (1)](LinearExits.md) with $\gamma=1/2$.

Let $r_i$ be the number of permanent classes represented below $b^{i-1}$. We have
$$
        r_i=\min_{j\ge i}|g_{i,j}(V_i)|,\qquad
        N_b(e)=\lim_{i\to\infty} r_i . \tag{3}
$$
Indeed for a fixed finite domain there are only finitely many meeting pairs, and their meeting positions can all be passed together. The sequence $r_i$ is nondecreasing. This monotonicity refers to the minimum in (3). In sufficiently large bases the sequence stabilizes to a finite integer, with no asserted stopping rule for detecting its last increase.

## 2. Computing one level and one transition

At all large levels let $p=k-1$, $J=e+Dp<b^p$. The image at the end of the **first** child from its whole domain below $b^p$ is exactly
$$
                    W=\{J-1-F(r):0\le r<J,\ F(r)<J\}. \tag{4}
$$
The last input has the form $b^p-1-r$. Complementation gives exactly the displayed offset, and conversely each such input itself realizes the crossing. When $e=0$, the excluded fixed point cannot cross.

For a local drift $d>0$ denote the first exit at $b^p$ on offsets by $f_{d,p}$. When $e+Dk<b^{k-1}$ all the needed offsets fit into a child. Thus $V_k$ results from applying
$$
                   f_{e+1,k-1}, f_{e+2,k-1},\ldots,f_{e+D,k-1}
$$
successively to $W$. Similarly $g_k$ uses $f_{e+1,k},\ldots,f_{e+D,k}$ on $V_k$. These formulas also show why (1) need not be onto. The new domain in the first child for $V_{k+1}$ is larger than that represented by $V_k$.

By [ExitCertificate, Section 2](ExitCertificate.md) the tables for these calls cost $O_b(k^2(e+k))$ operations and $O_b(k(e+k))$ stored integers at fixed base. One may compute both levels with the same bottom-up table, of common width $e+D(k+1)$. To evaluate $E_k(x)$ for a specified $x$, keep its path down the tree of children containing $x$ and use the completed tables for all later children. The leaf has width at most $b(e+D(k+1))$. One can also retain all levels for convenience, still using polynomial space. When $e=0$ a row at drift zero can assign an unused mark to input zero. A query with positive input never calls that entry. The [implementation](verify_exit_stream.py) uses an explicit stack for a specified start and the bottom-up method for the level sets. For the finitely many small levels at a fixed drift one can always iterate directly.

Thus for $e\le\sqrt k$ the construction costs polynomial time in $k$ at fixed $b$, including bit operations. The dependence on a growing drift through its numerical size matters. This is not a polynomial bound in the digit length of an unrestricted variable drift.

## 3. An infinite test

Start after all labels are present. At level $i$ mark every position in $V_i$. At each step replace the marked set by its image under $g_k$. If it has one member per label, report success and mark **all** positions of the new level for the next trial. New positions are otherwise ignored. Then
$$
 \boxed{\quad \text{one permanent class per label}
           \quad\Longleftrightarrow\quad
                 \text{infinitely many successes}.\quad} \tag{5}
$$
For sufficiency take the first trial beginning after two prescribed starts have entered the domains and use (2) at its successful end. For necessity use (3) at the beginning of each trial. The same proof works with a bound of $q$ on the total number of classes, by testing at most $q$ marked positions instead.

Number each $V_k$ in increasing order. With $|V_k|\le C m$, at a fixed base the maps and labels have finitely many possible encodings. Given these encodings the test needs just a subset of a fixed finite set, plus a success indicator. It works from any sufficiently late initial level. The exact algorithm with a variable-length list can start from any level containing all labels and needs no value of $C$. It eventually uses boundedly many marks. This test does not construct an automaton reading the digits of a start as in [InvariantMatrix](InvariantMatrix.md).

In particular (5) has the form $\forall n\,\exists j\ge n$ with a computable test at $j$. It gives no finite certificate that a trial will **never** finish. Bounded width alone cannot express this property by a universal family of tests that inspect finite prefixes of arbitrary input streams. To see the limitation of this representation, in an abstract two-position sequence take one label and use a constant map on a binary input symbol 1 and the identity on 0. Both positions are offered at every new level. The successes now occur infinitely often exactly when the input has infinitely many ones. Every finite prefix extends to a stream with infinitely many ones, so no failing stream can have a finite prefix certifying failure. This example concerns general sequences of maps and gives no undecidability assertion for digital rivers.

## 4. What can be decided for a fixed base and drift?

For every sufficiently large **fixed** $b$ and **fixed** $e$ the meeting relation is computable in the nonuniform sense that there exists a terminating algorithm for that instance. Choose one integer from each of the finitely many permanent classes in [LinearClasses](LinearClasses.md). With this finite list built into the algorithm, search in parallel for meetings of each input with the listed representatives. Every input eventually finds exactly one representative, and comparison decides the question. The argument does not extract the list uniformly from $b,e$.

A separate time bound is available with advice, meaning an auxiliary string depending on the input length but shared by every pair of that length. At digit length at most $n$, use level $k=n+1$. For each position of $V_k$ record the index of the least position in its eventual equivalence class in this level. The table is at most $O(m\log(2m))$ bits for all sufficiently large $n$. Compute the level and both first exits by Section 2, then use two lookups in the table. This takes polynomial time in $n$ with that advice. For small lengths one may hardcode the finite exceptions at the given $b,e$.

The advice is even computable for each fixed instance by the representative argument, without a polynomial time bound for computing it. Alternatively the partitions read from $g_{k,j}$ give successively coarser guesses with at most $|V_k|-1$ strict changes as $j$ grows. Recognizing when no more changes will occur is precisely the missing step in using these guesses alone.

The [integer checks](verify_exit_stream.py) compare (1), (2), (4) and each trial against exhaustive finite domains at small depths. They use no list of permanent representatives.
