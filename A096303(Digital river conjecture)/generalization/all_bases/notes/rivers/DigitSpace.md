# Removing cancellation in a fixed digit-sum formula

Let $b\ge2$, $s=s_b$, $D=b-1$ and $m$ the odd part of $D$. Write $w_b(a)$ for the integer obtained by removing from $a$ all prime factors dividing $b$, preserving its sign, and put $w_b(0)=0$. For vectors the operation acts coordinatewise.

**Theorem.** In the setting of [DigitRules, Section 1](DigitRules.md), remove condition (2). For every fixed formula (1), the fraction of parameters giving a rising pair still distinct after $n(L)+1$ steps tends to zero. The convergence is uniform in the additive constants. This extension is qualitative. The rates and growing program lengths in DigitRules retain their stated hypotheses.

The issue is an intermediate input whose coefficient of the varying parameter is zero. If the high digit contributions to that same input also cancel, the first set of switches need not randomize it. We show how to add independent variables, one at a time. The proof needs this procedure only on a **fixed** list of early computations, before applying the long tail estimate.

## 1. A linear algebra observation

Let $B$ be an integer strictly lower triangular matrix of size $s_0$. Consider a rational subspace $V\subseteq\mathbb Q^{s_0}$ with the property
$$
 B w_b(v)\in V\qquad (v\in V\cap\mathbb Z^{s_0}). \tag{1}
$$
Partition the coordinates whose restrictions to $V$ are nonzero into classes of proportional linear forms, allowing negative factors. Write $w_G(v)$ for $w_b(v)$ with every coordinate outside a class $G$ set to zero.

Then $B w_G(v)\in V$ for every integral $v\in V$. To see this choose an integral $y\in V$ vanishing on $G$ and nonzero on every other nonzero coordinate. Such a choice exists because a different class restricts nontrivially to the kernel of the form defining $G$. A finite union of proper hyperplanes cannot cover a vector space over $\mathbb Q$ (take the product of their nonzero defining forms), and we may clear denominators. With only one class take $y=0$. For all sufficiently large $K$,
$$
 b\big(w_b(y+b^K v)-w_b(y)\big)
 -\big(w_b(y+b^{K+1}v)-w_b(y)\big)=(b-1)w_G(v). \tag{2}
$$
Indeed at each nonzero $y_j$ the prime valuations for primes dividing $b$ are unchanged in both translations, so the linear terms cancel. At zero coordinates $w_b(b^K v_j)=w_b(v_j)$. Apply $B$ and (1).

Consider a consecutive segment of the rows in which
$$
 B_{i+1,*}=B_{i,*}+\mathbf e_i^{\mathsf T}, \tag{3}
$$
where $\mathbf e_i$ is the $i$-th coordinate vector. This is precisely what happens when one further digit sum is added at every step. If the first coordinate of the segment is nonzero as a form on $V$, then all its coordinates are nonzero and no two of them are proportional.

Indeed suppose the claim holds through $i$. Let $G$ contain $i$ and choose $v$ with $v_i\ne0$. The earliest coordinate of $G$ vanishes on $B w_G(v)$ by strict triangularity, so all of $G$ vanish on this vector by proportionality. By (3), coordinate $i+1$ has value $w_b(v_i)\ne0$. It cannot be zero as a form on $V$, or proportional to coordinate $i$. More generally if it is proportional to an earlier coordinate $j$ of the segment, use the class of $j$ instead. That class occurs only once between $j$ and $i$ by the induction hypothesis. Telescoping (3) gives a nonzero difference $w_b(v_j)$ for a suitable $v$, whereas both coordinates would vanish on $B w_G(v)$. This proves the assertion.

In fact projection of $V$ onto the segment is surjective. For each $i$ except its last row, the vector $B w_G(v)$ just constructed has zeros on all segment rows up to $i$, since the form of class $G$ has not occurred earlier in the segment and (3) telescopes. Its entry at $i+1$ is nonzero. Together with any vector nonzero on the first row these projections give a triangular basis.

## 2. Enlarging the coefficient space in a digit experiment

For a fixed integer matrix $A$ with $s_0$ rows consider
$$
 Y_i=C_i+A_{i,*}U+\sum_{j<i}B_{ij}s(Y_j), \tag{4}
$$
with arbitrary integer constants and independent uniform coordinates of $U$ in $[0,b^l)$. We bound the probability of events on the residues modulo a **fixed** power $S$ as $l\to\infty$. We can require side conditions on the outcomes being counted, in particular that all inputs to digit sums are nonnegative. We also allow a modular version where each row is reduced to its least nonnegative residue modulo a common power $P\ge b^l$ after updating, before its digit sum is taken.

Suppose the column space $V$ of $A$ does not satisfy (1). We claim that the probability is bounded above by a bounded sum of mixtures of experiments of the same form with strictly larger column space, plus $o(1)$. The input lengths of the new experiments tend to infinity. The number of mixtures and all possible new matrices depend only on $b,A,B$. No bound on the constant terms or on $P$ is needed.

**Two cuts.** Put $P_0=b^l$. Guess the quotients of the $Y_i$ at $P_0$ in increasing order of $i$. Once the preceding quotients are fixed, the variation in $A_{i,*}U$ is $O(P_0)$ and the unknown sum of the lower digit contributions is $O(l)$. This allows $O(1)$ possible quotients, also if we first reduce modulo $P$ since $P_0\mid P$. Fixing one guess at each row, keep the low recurrence modulo $P_0$ with the high digit sums absorbed in the constants. On a valid outcome this uses $s(y)=s(\lfloor y/P_0\rfloor)+s(y\bmod P_0)$ for nonnegative $y$.

Put $l_1=\lfloor l/3\rfloor$ and $P_1=b^{l_1}$. Write $U=u+P_1 v$ with independent uniform vectors on the two digit ranges. For each row of the low recurrence, guess the quotient at $P_1$ **after subtracting** the term $P_1 A_{i,*}v$ and before reduction modulo $P_0$. The only varying terms remaining have sizes $O(P_1)$ and $O(l)$, so again there are boundedly many choices. The quotient of $Y_i\bmod P_0$ at $P_1$ therefore has the form $(p_i+A_{i,*}v)\bmod (P_0/P_1)$ on valid outcomes, with $p_i$ fixed. Consequently the lower recurrence for $X_i=Y_i\bmod P_1$ is
$$
 X_i=\left(C'_i+A_{i,*}u+
    \sum_{j<i}B_{ij}\big(s((p_j+A_{j,*}v)\bmod(P_0/P_1))+s(X_j)\big)\right)\bmod P_1. \tag{5}
$$
For an upper bound use a union over the guesses. Each guessed recurrence (5) is run on the full independent variables, since any extra outcomes can only increase the bound. Impossible negative nonmodular quotients need not be used.

**Producing a new direction.** Since (1) fails, choose an integral vector $z$ with $B w_b(Az)\notin V$. Indeed a violating vector is a rational combination of columns, which can be cleared of denominators because $w_b(av)=w_b(a)w_b(v)$ for every positive integer $a$. Choose an integer row $\lambda$ annihilating $V$ with $\lambda B w_b(Az)\ne0$. Fix these choices for each matrix $A$.

Reserve disjoint blocks of a constant number of digits in $v$, using the same positions in all its coordinates. Given the lower digits, a block with vector value $v'$ influences the high digit sums in (5) by the block digits of $p'_i+A_{i,*}v'$, for fixed signed incoming offsets $p'_i$. There are two choices within the block with identical outgoing quotients and digit change vector $\delta$ satisfying
$$
 \lambda B\delta\ne0 . \tag{6}
$$
To prove this, restrict to $v'=v_*+z V'$ with scalar $0\le V'<b^{f_0}$. Use scalar slopes $Az$ and weights $\lambda B$ in [AffineCarries, Sections 2 and 4](AffineCarries.md). Zero slopes have no effect. The total weight of all roots is $\lambda B w_b(Az)\ne0$, so at least one class has nonzero weight, including when slopes repeat. Those sections use only the root construction and a nonzero class. The affine progression argument of Section 3 there is unnecessary. They give two consecutive scalar choices below $b^{f_0}$, for some fixed $f_0$ independent of the incoming offsets. To fit the vector choices, take $(v_*)_j=b^{f_0}\max(0,-z_j)$ and enlarge the block length by a fixed constant depending on $z$. The scalar construction applies to the offsets including $A v_*$. Equal quotients at $b^{f_0}$ imply equal quotients at the larger block boundary and the same changes in digit sums. This proves (6).

As in [AffineMixing, Section 3](AffineMixing.md), expose blocks from low to high, testing for the two assignments, hiding the orientation on success and exposing the block on failure. Outgoing quotients agree, so the test probability is a fixed positive constant and the hidden orientations are independent fair bits. With probability $1-o(1)$ a common $\delta$ occurs on at least $c_*l$ successful blocks for some $c_*>0$, by the binomial variance bound and finiteness of the possible vectors. Keep just these bits hidden. The vector of high sums is now a constant plus $\delta Z$ for a fair binomial $Z$ with at least $c_* l$ trials.

For $l'=\lfloor(\log_b l)/4\rfloor$, average this binomial on aligned blocks of $b^{l'}$ consecutive integers at total variation cost $O(b^{l'}/\sqrt l)=o(1)$. Conditional on the block it becomes a constant plus a uniform variable of that length. Expose also all digits of $u$ at positions $l'$ and higher. This gives (4) modulo $P_1$ with input length $b^{l'}$ in each coordinate, and new matrix
$$
 [\,A\mid B\delta\,].
$$
By (6) the dimension strictly increased. All reductions preserve the residues modulo $S$ for sufficiently large $l$. This proves the claim.

## 3. A small set of residues at a formerly constant row

The dimension can increase at most $s_0$ times. With fixed initial matrices there are only finitely many possible matrices after this bounded number of stages. All input lengths still tend to infinity, since only finitely many logarithms were taken. The combined upper bound has bounded total mass (a constant depending on the original system) and error $o(1)$. Its terminal experiments have column spaces satisfying (1).

Suppose a specified row belongs to a segment as in (3) whose first coordinate was already nonzero on the original column space. In every terminal experiment its coefficient row is nonzero by Section 1. For any set $E$ of residues modulo $S=b^h$, the limiting upper probability that the specified row belongs to $E$ modulo $S$ is
$$
 \ll_{b,A,B} \frac{(1+h)|E|}{S}. \tag{7}
$$
Here $S$ and $E$ are held fixed during the limit and the constant is independent of them. Indeed expose all coordinates but one with a nonzero coefficient at the specified row. Expose also all its digits at positions $h$ and above. There is one independent uniform variable below $S$. Guess the quotients at $S$ for each preceding row as in the first cut, at bounded cost since $O(h)$ is $O_b(S)$. Modulo $S$ the target is then a fixed constant plus a nonzero bounded multiple of this variable plus an integer of magnitude $O(h)$ from low feedback. Enlarge $E$ by this last interval. Each residue of the affine part has probability $O(1/S)$ by spacing. The finitely many branch factors are absorbed into the constant in (7).

This also works with one initial parameter uniform on a general interval of length $L$. Use full blocks of length $b^{\lfloor(\log_b L)/2\rfloor}$ and a remainder of negligible mass, incorporating their starting values into the constants.

**Joint version.** If a segment in Section 1 has length $j$, the limiting upper probability of **any prescribed tuple** of its residues modulo $S$ is
$$
 O_{b,A,B}((1+h)S^{-j}). \tag{8}
$$
Select $j$ variable columns with a nonsingular minor on the segment. Expose the other variables and all digits of the selected variables above the cut. The remaining $j$ lower parts are independent uniform residues. Guess the high quotients as before at bounded cost. The feedback below the cut for the first row of the segment has $O(1+h)$ possibilities. For a prescribed tuple, (3) fixes the change in that feedback at every subsequent row, since each added digit sum below the cut is now specified. Thus each guess and each first feedback give one linear system modulo $S$. For the selected minor of determinant $\Delta\ne0$, multiplication by its adjugate bounds the number of solutions by $|\Delta|^j$, independently of $S$. All possible minors come from a finite list. If the segment starts at the first row of the system, there is no first feedback and the factor $1+h$ can be omitted.

## 4. Application to a witness formula

Only the case $c=-pr$, $p\ge1$, of [DigitRules](DigitRules.md) needs attention. Use as a fixed segment of (4) the input $x$ and its first $p$ iterates. All preceding auxiliary rows are included. The first slope $c$ is nonzero and consecutive rows of this segment satisfy (3) because every update adds a drift and the digit sum of the previous position. In particular (7) holds at the input $T_d^p(x)$ of slope zero, even if condition (2) of DigitRules fails.

For clarity about the order of limits, keep the initial segment of **unmixed times** in DigitRules fixed, independently of $L$. The only change needed in its separation argument is to omit the earlier zero-slope row from the determinant requests. This is allowed by treating its final vector exactly as for a zero-slope auxiliary row in Section 3 there. If that vector is nonzero, its determinant with a late target is nonzero using column zero and any nonzero component. If it vanishes, guess the quotient at the last cut. Thus for events on the late residues alone we retain the upper bound by a fixed multiple of the independent uniform law plus $o(1)$, with no restriction on the earlier low digits. The separating index $k_0$ is fixed because the list and coefficients are fixed. Take it beyond time $p$.

Apply (7) separately to every input in the fixed initial segment, extending the segment of (4) to include all those inputs, in the original experiment. For large fixed $h$ discard if any of these residues modulo $b^h$ lies within $m+C h$ of an endpoint, where $C$ exceeds $D$ times the length of the segment plus $D$. The limiting upper discarded fraction is $O((1+h)^2/b^h)$. For every retained path the actual signed gap at the start of mixing is now $O(1+h)$ by the digit bound at each step, starting from $m$. It is divisible by $m$.

For each of these finitely many possible signed gaps apply the [finite-window coupling](LocalMeeting.md) to the late uniform residues. Take the union of the resulting failure tests on the late residues alone, so no independence from the early gap is required. The upper bound is $O((1+h)^2/\sqrt n)+o(1)$, tending to zero at fixed $h$. First let $L$ tend to infinity and only then let $h$ increase. This proves the theorem. $\square$

The [linear algebra examples](verify_digit_space.py) use exact rational arithmetic to check (2) and the successive directions in (3). They illustrate why cancellation at one level is not conclusive. The theorem gives no uniform rate as the number of auxiliary computations grows.

## 5. A necessary growth of local descriptions

Fix the base, a label and positive integers $s_*,m_*$. Partition the dyadic drift interval $[X,2X)$ into $P_X$ consecutive pieces. In each piece give the programs of [DigitRules, Section 5](DigitRules.md) a menu of at most $m_*$ arbitrary integer constants and at most $s_*$ instructions each. Here there is **no** slope condition. The menu is common on each piece. We may pick the pieces and menus after seeing all the exit maps. At each drift we may then pick any program, with no restriction on how that choice is made.

If $P_X=o(X)$, the fraction of drifts at which even one such program gives a rising edge with distinct exits in the [diagonal test](RankDensity.md) is $o(1)$. Indeed for a fixed menu size and number of instructions there are only finitely many syntactic programs. Expanding each as in DigitRules gives a fixed list (1) of that note with $r=1$, allowing different additive constants on each piece. Apply the theorem and sum over the finite collection. The bound is uniform in the menus. For any fixed length cutoff the shorter pieces have total length $o(X)$, and on longer pieces the upper bound tends to zero as the cutoff increases. An edge in the diagonal test stays below the exit boundary throughout the required short time even when the entire dyadic length is used for that time.

Consequently if $\rho(d_*)>1$ on the label, then to describe a fixed positive proportion of the required witnesses in this model one needs $\Omega(X)$ pieces. More explicitly, given the desired proportion, take a fixed cutoff making the contribution of long pieces less than half that proportion. The short pieces must then have total length proportional to $X$. The conclusion applies to any choice of rising witnesses, including the least ones.

This gives a sufficient route to the full conjecture. For each label it would be enough to show that whenever the diagonal test has witnesses at almost all drifts, some fixed positive fraction of them on a dyadic subsequence admits descriptions of the above kind with $o(X)$ pieces. Such descriptions have not been obtained. The bound concerns only the stated instructions and shared menus. It places no restriction on the existence of a general algorithm for finding an exit.
