# One drift for several intervals at arbitrary locations

Let $b\ge2$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_d(x)=F(x)+d$. We allow any fixed number of sets of inputs. Their first images may be very far apart from set to set. All positions and drifts are nonnegative integers.

**Theorem.** Fix $k\ge1$. There is an $\eta=\eta(b,k)>0$ with the following property. Fix $0<\beta<1$. Let $I$ be an interval of $L$ consecutive drifts, $M=\lfloor\log_b L\rfloor$ and $n=\lfloor M^\eta\rfloor$. Let $E_1,\ldots,E_k$ be nonempty sets satisfying
$$
 \log_b(2+\max I+\max\bigcup_y E_y)\le L^\beta,\qquad
 \operatorname{diam} F(E_y)\le n\quad(1\le y\le k). \tag{1}
$$
For all sufficiently large $L$, in **every** prescribed class modulo $D$ there is one $d\in I$ such that simultaneously for every $y$ and all $v,w\in E_y$,
$$
 T_d^n(v)=T_d^n(w)\quad\Longleftrightarrow\quad v\equiv w\pmod m. \tag{2}
$$
One may take the full preimages of the indicated first-image intervals, subject to (1). In particular (2) can identify inputs across a carry even when the original inputs are widely separated.

[DigitSteering](DigitSteering.md) reaches larger gaps for a single pair and has no size hypothesis. Here the number of positions in each interval can grow, and all the sets use the same drift. The construction uses [ClusterSwitches](ClusterSwitches.md) and a modification of the folds in [ChosenDrift](ChosenDrift.md). It does not require a random start.

## 1. Reserving the adjustable digits

Let $g_0$ be the bound on gaps in ClusterSwitches, enlarged to at least two. Use
$$
 0<\eta<\min\left(\frac1{10000 k g_0},\frac1{1000 k(4+\log_2 b)}\right),\qquad
 H=\lfloor M^{1/2}\rfloor,\qquad \lambda=\log_b M .
$$
All constants below may depend on the fixed parameters. Write $X_y=\min F(E_y)$ and $F(v)=X_y+w$ for $v\in E_y$, $0\le w\le n$. Fit a full aligned interval of $b^{M-1}$ consecutive drifts inside $I$. Its lowest $M-1$ digits are free. Put
$$
 a=\lceil (1+\beta)M/2\rceil,\qquad K=b^a .
$$
Between positions $a$ and $M-2$ fit disjoint blocks of $21e$ digits, where $e$ is as in ClusterSwitches. Number the units position zero. There are $\gg M/\log(2n)$ blocks. Their pattern vectors for the $X_y$ have at most
$$
 b^{21ek}=O_{b,k}\big(n^{21k(3+\log_2 b)}\big)
$$
possibilities. By our choice of $\eta$ one vector occurs at least $2knH$ times for large $M$.

For each eligible index $j$ of this vector with $g_0<j\le n-1$ and each target $y$, allocate $H$ disjoint pairs of these copies. Initialize every pair in its first assignment, fixing all other digits at or above $a$. Each switch preserves $d\bmod D$. We will use only one target at each index. Switching any number $l$ of its pairs, $0\le l\le H$, adds $Dl$ to the digit sum for that target at index $j$. All earlier sums for every target and the sums at indices $j<i<2j$ for the chosen target are unchanged.

## 2. Protecting the lower digits

Set $Q=b^{\lceil4\lambda\rceil}$. We choose the low part $u=d\bmod K$ once, in the class required by the drift congruence. We claim that for **every** setting of the switches, the positions
$$
 T_d^i(v)=K q_{y,i}+z_i(v),\quad
 q_{y,i}=\lfloor(X_y+i d)/K\rfloor,\quad 0\le z_i(v)<K
 \tag{3}
$$
for $v\in E_y$, $1\le i\le n$, have these properties.

1. At each $y,i$ the suffixes $z_i(v)$ lie in one aligned block of width $Q$.
2. The initial suffixes are $(X_y+u)\bmod K+w$, where the reduction is made before adding $w$. All subsequent updates within the set are
$$
 z_{i+1}(v)=F(z_i(v))+c_{y,i}+s(q_{y,i}), \tag{4}
$$
where $c_{y,i}=u-K(\lfloor(X_y+(i+1)u)/K\rfloor-\lfloor(X_y+i u)/K\rfloor)$ is fixed. It can be negative. The dependence of $s(q_{y,i})$ on switches is exactly that of Section 1 since the blocks are above the cut.

To prove this, first note that
$$
 T_d^i(v)=X_y+i d+w+\sum_{j=1}^{i-1}s(T_d^j(v)).
$$
All digit lengths through time $n$ are $O_b(L^\beta)$ by (1) and the bound $T_d^i(v)\le2^i(v+\max I+1)$. Choose $u_0$ a multiple of $Q$ in $[0,K)$ so all $(X_y+i u_0)\bmod K$ stay at least $C n(L^\beta+Q)$ below $K$, for sufficiently large fixed $C$. For uniform $u_0$ on the multiples of $Q$, each test excludes a fraction at most $(C n(L^\beta+Q)+i Q)/K$ by spacing. The sum tends to zero. For $u=u_0+v_0$, $0\le v_0<Q$, this ensures (3) and hence (4), and $q_{y,i}$ is independent of $v_0$.

With all switches off, denote the quotients by $q_{y,j}^0$. Modulo $Q$, the suffix at time $i$ is
$$
 X_y+i v_0+\sum_{j<i,\ j\ge1}s(q_{y,j}^0)+
 w+\sum_{j<i,\ j\ge1}\big(s(q_{y,j})-s(q_{y,j}^0)+s(z_j(v))\big).
 \tag{5}
$$
The part starting with $w$ has absolute value $O_b(n M)$, since only the $M$ free digit positions can contribute to changes of the high sums and $z_j<K$. Keep the first three terms together at distance greater than this bound from multiples of $Q$. Again spacing gives a discarded fraction $O_b(kn^2 M/Q)=o(1)$ for uniform $v_0$. A prescribed residue modulo $D$ retains a positive fraction before these exclusions. The resulting suffixes lie in a single $Q$-block for each $y,i$, because the high quotients in (3) are common within each set and $Q\mid K$. This proves both properties.

For later use, [ChosenDrift, Section 1](ChosenDrift.md) gives the following bound for any set of diameter $W$ in one aligned block of width $b^R$. Under $F$ followed by a translation its diameter is at most
$$
 \max(W,DR)+2D p+2,\qquad p=\min\{l\ge1:b^l>W\}. \tag{6}
$$
Applying (6) with $R=\lceil4\lambda\rceil$ at every step gives, simultaneously for all settings,
$$
 W\le n+5D\lambda+4D\eta n\lambda \tag{7}
$$
for all large $M$. Indeed while the width is at most $M^{3\eta/2}$, the error $2Dp+2$ is at most $4D\eta\lambda$ for large $M$. The right side of (7) is below that provisional bound, proving the estimate by first crossing.

## 3. A fold followed by several prescribed updates

Use successive eligible indices $j<j'$ after $g_0$, so $j'-j\le g_0$ and $j'<2j$. At index $j$, previous choices have fixed the relative positions at input time $j+1$ for the target. The least of them can be translated through $H+1$ values of spacing $D$ by (4). Consider the $j'-j$ applications of $F$ at input times $j+1,\ldots,j'$. All intermediate translations for this target are fixed, since its index $j$ switches leave those sums unchanged and later switches do not affect them. The last translation at $j'$ is immaterial to the resulting diameter and equalities.

We justify a precaution to handle the intermediate steps. Suppose we prescribe the least input modulo $b^{r+1}$ to a value $v_*$ with $v_*+W<b^{r+1}$, where $W$ is the input diameter. Let $C$ be a sufficiently large constant depending on $b,g_0$, and $B_*=b^{r+C}$. Suppose
$$
 H\ge 4B_*,\qquad W+g_0D(r+C)<b^r . \tag{8}
$$
Then we can realize this prescription and keep every input set in the group in a single aligned $B_*$-block at each step. The block may change at each step.

Indeed take a full $B_*$-block inside the range of the progression. By coprimality the permitted least inputs with the prescribed residue have spacing $D b^{r+1}$. Take $4^{g_0}+1$ consecutive such candidates, with room for their whole sets, possible by increasing $C$. Initially they have a common block prefix. Until a split, the common translations and the digit sums of these block prefixes act equally on all the candidates. After $l$ applications, along any given sequence of block prefixes each candidate lies in its own original interval translated by a common amount and enlarged to the right by $lD(r+C)$. This follows by splitting off the digit sum of the last $r+C$ digits at each step.

These enclosing intervals are disjoint by (8). Within one sequence of prefixes their union has span less than $2B_*$, since the initial span is at most $B_*$ and the enlargement is less than $b^r$. At most two boundaries of $B_*$-blocks can therefore split intervals, costing at most two candidates. Group the survivors by the next block, producing at most three sequences from each old one. After fewer than $g_0$ such tests the total discarded is at most $2\sum_{l=0}^{g_0-1}3^l<4^{g_0}+1$. Thus a candidate survives. The reasoning uses actual nonnegative suffixes from (3) even when the translations in (4) are signed.

For large $W$ take
$$
 r=\min\{\lfloor W/(2D)\rfloor,\lfloor\lambda/4\rfloor\},
 \qquad v_*=b^r-\lfloor W/2\rfloor .
$$
The conditions in (8) and the required room hold above a fixed threshold $W_*$ for large $M$. For the capped choice use (7) and $3\eta/2<1/4$. The first set now straddles a multiple $A$ of $b^r$ with $\nu_b(A)=r$. For inputs on its two sides,
$$
 F(A-u)-F(A)=Dr-1-u-s(u-1),\qquad
 F(A+v)-F(A)=v+s(v)
$$
for $1\le u\le\lfloor W/2\rfloor$ and $0\le v\le\lceil W/2\rceil$. Since $Dr\le W/2$, the new width is at most $W-Dr+2Dp+2$. Apply (6) for the remaining steps with $R=r+C$. The bound $D(r+C)\le W-Dr+DC$ yields
$$
 W_{\rm out}\le W-Dr+DC+g_0\big(2D(1+\log_b(2W))+2\big). \tag{9}
$$
For the provisional bound $2W$ used here, the cumulative error is less than $W$ above a fixed threshold, so induction validates it. Increasing $W_*$ if necessary, the uncapped case gives $W_{\rm out}\le3W/4$. In the capped case $\log_b W\le (3\eta/2)\lambda$ and our choice of $\eta$ gives $W_{\rm out}\le W-D\lambda/8$ for large $M$.

## 4. Finishing the sets in turn

At a bounded width we can retain a bounded width for any fixed number of groups by (8) and (6), choosing a sufficiently large fixed $r$ afresh at each group. Use this if needed until at least $\alpha$ steps have elapsed. Differences of shifted residues double modulo $D$, so positions from the same original residue modulo $m$ now differ by multiples of $D$.

Choose any such pair still distinct in the current set, at distance $g$. Put $R=(g+1+s(g-1))/D$, an integer since $D\mid g$. Place the lower member at $A-1$ with $\nu_b(A)=R$. Then $g<b^R$ and
$$
 F(A-1)=F(A+g-1)
$$
by the carry identity of [DigitSteering, Section 5](DigitSteering.md). This requires just a prescribed position inside a sufficiently large fixed block. More explicitly, within the $b^{r+1}$ suffix choose a multiple $A$ of exact order $R$ with room for the bounded set on both sides. Prescribe the least input accordingly and apply (8) with $r$ sufficiently large. Subsequent widths through this group are bounded by (6). Each such group removes a distinct position, and the number to remove is at most $W_*+1$ once the width has fallen below threshold. All constants obtained by these finitely many choices depend only on the fixed parameters.

For each target in turn use consecutive groups until it is finished. Any later switches leave all preceding sums in (4) unchanged and can only translate the outputs of the last group together. Thus equalities already obtained persist, including after passing from suffixes to actual positions by (3). The other sets can wait because (7) holds uniformly.

For each target the number of capped groups needed is at most
$$
 1+\frac{8(n+5D\lambda+4D\eta n\lambda)}{D\lambda}
 \le (32\eta+o(1))n .
$$
The uncapped groups and the final bounded-width stage cost $O_{b,k}(1+\log(2+n))$ more. There are at least $n/g_0-O(1)$ groups before time $n$, allowing for the initial indices and for a last unused eligible index. Since $32k\eta<1/g_0$, all $k$ targets fit. Each choice sets actual digits of the same drift. At the end fix unused pairs in their initial state. A meeting at equal times persists, and different residues modulo $m$ cannot meet at equal times since $2$ is a unit modulo $m$. This proves (2). $\square$

## 5. A restriction on the common partitions

In [CommonTransversals](CommonTransversals.md) let $P=b^h$ and take $L$ consecutive drifts in its input interval, with $\log_b L\sim h$. For any fixed $k$, specify $k$ intervals of first images of diameter at most $\lfloor(h/2)^\eta\rfloor$ anywhere in $F([0,2P))$ (or in its enclosing interval). In each prescribed drift class modulo $D$ there is a **single** partition $\mathcal K_d$ for which every one of these intervals contributes at most one part per phase. Indeed (1) holds with $\beta=1/2$ for their preimages restricted to $[0,2P)$, ignoring empty sets. The time $n$ precedes the first exits since $2P(1+n)<b^{2L}$ in the rectangle. Within one phase membership in the chosen label is common, and (2) forces a common exit. The same conclusion holds in [TowerPartitions](TowerPartitions.md) for sets satisfying (1) in its final domain, since the last boundary is beyond these steps.

The intervals can be specified after seeing the exit sets and before choosing the drift. Nothing forces the same partition for every possible family of intervals. Section 6 gives a version with different step counts in neighborhoods of later positions. The [group examples](verify_group_folds.py) test the intermediate block precaution and the width estimates on finite sets.

## 6. Simultaneous meetings along the initial segments

There is a stronger version with an explicit allowance for perturbations. Let
$$
 t=\lfloor n/3\rfloor,\quad B_0=\lfloor D\eta n\lambda\rfloor .
$$
For each $v\in E_y$ allow **any** integers $\epsilon_i$ with $\sum_{i=1}^t|\epsilon_i|\le B_0$, independently for each path. Use
$$
 Z_0=v,\qquad Z_i=T_d(Z_{i-1})+\epsilon_i\quad(1\le i\le n),\qquad
 \epsilon_i=0\quad(i>t).
$$
One $d$ in the prescribed class of $I$ works for every such path. Within each $E_y$ the final values agree exactly when the following residues agree:
$$
 2^t(v+d)+\sum_{i=1}^t2^{t-i}\epsilon_i\bmod m . \tag{10}
$$
In particular the errors may be chosen after the drift is known.

**Proof.** Put the free block of $M-1$ digits in the upper portion of $I$ with all drifts at least $L/4$, possible since two lengths $b^{M-1}$ sum to at most $L/2$. This ensures that all updates stay nonnegative. In Section 2 use $Z_i$ in (3), add $\epsilon_{i+1}$ on the right of (4) and add $\sum_{j\le i}\epsilon_j$ on the right of (5) and in the expression for the actual position. The initial suffix gains $\epsilon_1$. In the first spacing test avoid **both** ends of the $K$-block with the same margin, at most doubling the discarded proportion. The digit bound still holds since $Z_i\le2^i(v+\max I+B_0+1)$. The second spacing test is unchanged since $B_0=o(nM)$. Thus the same two cuts work for every path.

For (7) apply (6) to each **pair** of paths, keeping track of the cumulative sum of their two absolute errors. At the first step the separation is at most $n+|\epsilon_1|+|\epsilon'_1|$. At subsequent steps the error-free bound is followed by an increase of at most $|\epsilon_i|+|\epsilon'_i|$. Hence the simultaneous width bound is now
$$
 W\le n+5D\lambda+4D\eta n\lambda+2B_0 .
$$
The same first-crossing proof applies. This pairwise argument charges each path's budget once.

Use only indices after $t$, and take the set of all suffixes reached from each $E_y$ with all allowed errors. It is finite, its width has the stated bound, and after $t$ all translations are common within the set. The switches used for control cannot change the sets of earlier suffixes. The capped groups now cost at most $(48\eta+o(1))n$ per target. There are at least $(2/3)n/g_0-O(1)$ groups available, sufficient with the same $\eta$. Wait at least $\alpha$ ordinary steps after the errors before using the final pair placements, automatic before the bounded stage if necessary by skipping $\alpha$ initial indices. Doubling the shifted residue and adding each perturbation gives (10) at time $t$. The subsequent steps preserve distinctions modulo $m$ and the final placements identify every equal residue. $\square$

**Consequence at a fixed external drift.** For $1\le i,j\le t$, $v,w\in E_y$ and integers $|u|,|u'|\le B_0$, put
$$
 a=T_d^i(v)+u,\qquad a'=T_d^j(w)+u'.
$$
By allowing just one error on each path,
$$
 T_d^{n-i}(a)=T_d^{n-j}(a')
 \quad\Longleftrightarrow\quad
 2^{t-i}(a+d)\equiv2^{t-j}(a'+d)\pmod m . \tag{11}
$$
Thus there are whole intervals of perturbations at each positive time in the initial segment. The lag in (11) can be any integer between $1-t$ and $t-1$.

Fix now any external drift $e$. For arbitrarily large $L$ the chosen $d$ exceeds $e$. Let $U$ be the repunit of length $d-e$ and take $Y=U b^l$ with $b^l$ greater than all local positions up to time $n$, including the perturbations. For $0\le z<b^l$ one has $T_e(Y+z)=Y+T_d(z)$. Consequently (11) holds for $T_e$ at $Y+a,Y+a'$ with $a+d,a'+d$ replaced by $Y+a+e,Y+a'+e$. These intervals belong to one common translated block. Their central positions lie on the forward paths of the translated starts $Y+v$. Increasing $l$ gives arbitrarily high placements. This does not guarantee that a given pair of original orbits reaches the selected intervals.

## 7. Counting the choices

For the parameters of Section 1 there are at least
$$
 L\, b^{-O_{b,k,\beta}(M^{1/2+\eta}\log(2M))}
 \tag{12}
$$
distinct drifts in the requested class satisfying Section 6. In particular the exponent of $L$ in this lower bound tends to one.

Indeed the assignments in Section 1 touch at most $42e k nH$ digits in the free block, including both guards. The remaining digits at or above $a$ can be filled arbitrarily. For **each** such filling, the two spacing tests in Section 2 leave at least a fixed positive fraction of the $K$ choices of $u$ in the required congruence class. The first test retains $1-o(1)$ of the $u_0$, the second retains $1-o(1)$ of the $v_0$ uniformly in the retained $u_0$, and a class modulo $D$ has fraction $1/D+O(1/Q)$ among the $v_0$. The proof of the tests is unchanged with errors as in Section 6. Later switches preserve both the untouched digits and $u$. All these choices therefore give distinct final drifts. Use $b^{M-1}\ge L/b^2$ to obtain (12).

[Frequent translated intervals](FrequentIntervals.md) transfers this count to one fixed drift, allowing the starting location to vary. The [orbit examples](verify_simultaneous.py) enumerate all short error lists in finite instances and check the conclusions again inside a translated block. They do not estimate the asymptotic threshold.
