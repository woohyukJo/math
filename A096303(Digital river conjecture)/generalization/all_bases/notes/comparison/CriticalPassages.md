# Finite first-passage data at the fastest upper speed

Fix a phase set, modulus $M$, stride $q\mid b$ and base $b\ge3$ as in [GrowthEquivalence](GrowthEquivalence.md). Use the critical **upper** coefficient $a$ and fastest **upper** speed $V=b^v$ of that note and [CertifiedSpeed](CertifiedSpeed.md). We apply these two numbers to exact trajectories as well. As usual $D=b-1$ and $s=s_b$.

Put $L=b^h$, $B=b^{h-v}$, $H_h=h^{12}$. Take arbitrary nonnegative entries at clocks $t_0\in[0,B]$ divisible by $q$, with $x(t_0)\le H_h$. Apply
$$
 x(t+q)=F(x(t))+a-s(t),\qquad
 x(t)-t+a-q\equiv 2^{t/q}p\pmod M,\quad p\in\mathcal P,\quad F(x)=x+s(x). \tag{1}
$$
Stop at the first negative output or the first output at least $L$. For a first hit of $L$ by clock $B$ without prior loss record the triple
$$
 (\xi,\tau,w),\qquad
 \xi=2^{B/q}p\bmod M,\quad t_{\rm hit}=B-\tau,\quad x(t_{\rm hit})=L+w.
$$
The phase tag is evaluated at the **deadline**, even when the trajectory stops earlier. Write $\mathcal T_h$ for the set of all these triples. One may also use the upper inequality throughout and form its own sets.

**Theorem.** For every sufficiently large $h$,
$$
 \mathcal T_h\subseteq\mathcal T_{h-1}. \tag{2}
$$
The initial cutoff for (2) is computable. In particular the lead $\tau$ and overshoot $w$ are bounded independently of $h$, and the finite sets eventually stabilize. The conclusion applies separately to the exact and upper rules. It does not require every entry to hit. In particular an exact set is allowed to stabilize at the empty set.

An exact triple occurs at arbitrarily large scales if and only if a single reverse equation has an infinite branch in the narrow region of Section 3. This gives a second description of the eventual set without interchanging limits in the forward equation.

## 1. Removing the last matching prefixes

Let $P=L/b$ and $T=B/b$. Divide the clocks into $b$ intervals of length $T$ and in interval $j$ use $y=x-jP$, $u=t-jT$ for $0\le j<b$. Every nonnegative portion of $y$ obeys the upper inequality at the same coefficient $a$ by subadditivity. The two removed prefixes have equal digit sums and $jT$ induces an allowed rotation. For $0\le y<P$ exact updates stay exact, including the output of the crossing step.

For large $h$ we claim that **every** interval has
$$
 y<P-h_1^{20}\quad(0\le u\le T/b),\qquad
 y\le P+R_h\quad(0\le u\le T),\qquad h_1=h-1, \tag{3}
$$
with $R_h=O(h^6)$ and in fact $R_h=O(h)$ if effectivity of the constants is unnecessary. To see this, use the established faster test $A_{v+1}(h_1)$ of CertifiedSpeed. It has target $P-h_1^{20}$ and horizon $T/b$. Its entry allowance $\lceil b^{v+1}h^{16}\rceil$ dominates $H_h$, the $O(h)$ crossing heights from below $jP$, and $R_h$ below. For the first interval this proves the first inequality. Apply it likewise in each later interval using the preceding end bound.

On $[T/b,T)$ subtract $T/b$ from the local clock and use the nonnegative excess over $P$ in this interval. Its coefficient is again $a$, and each crossing from below has excess at most $I=Dh+|a|+q+2$. This bound also covers a crossing from below $jP$ by the digit length below $L$. The initial gap $h_1^{20}$ delays every such entry long enough for [FiniteBounds](../common/FiniteBounds.md), since every increment while below the pivot is at most $I$. Explicitly use the successful bounded test at $c=a$ with depth $r_0$, take $d=\max(r_0,\lceil\log_b I\rceil)$ and require $h_1^{20}>2I(b^{13d}+1)$. We may take $R_h=2b^{6d}$. The same argument using the linear late peak in FiniteBounds gives $O(h)$. This proves (3) by induction on the intervals, allowing original entries inside a later interval.

No hit of $L$ is possible before the last interval since $R_h<P$. There, take the last nonnegative portion of $x-(b-1)P$ ending with the hit. Its entry is at most $\max(R_h,I)\le H_{h-1}$. Every input before the hit is in $[0,P)$ in the new coordinates. Removing $(b-1)P,(b-1)T$ therefore gives a path for the preceding scale with unchanged $\tau,w$ and unchanged deadline phase. This proves (2). All cutoffs needed for (3) and the final comparison are effective by the polynomial estimates in CertifiedSpeed.

For later use this reduction also works if the outermost floor is $h^k$ for any fixed $k$. For $k>12$ invoke the same argument with the test floors $H_j(n)$ in CertifiedSpeed enlarged by an additional factor $(n+1)^k$ throughout its induction. The floor comparison there still holds eventually and the other size conditions still hold after increasing the cutoff. The first reduction then enters our usual floor at $h-1$.

## 2. Accuracy as a function of the remaining time

Suppose a hit as above occurs. For an earlier input at remaining time $u=B-t>\tau$ write $z_u=L-1-x(t)$. Then for either rule,
$$
 z_u\le Vu+O\left((1+\log(2+u))^{2+o(1)}\right). \tag{4}
$$
This estimate needs only the existence of the hit by $B$ and no entry bound at the earlier input. Here and below the $o(1)$ in an exponent is as $u\to\infty$.

Indeed every further gain before and including the hit is at most
$$
 I_u=2+|a|+D|v|+D(1+\lceil\log_b(2+u)\rceil),
$$
since $s(x)\le Dh$ below $L$ and $s(B-u')=D(h-v)-s(u'-1)$ for $0<u'\le u$. Choose $G=2 I_u(1+U_0(I_u))$ with $U_0$ from [GrowthEquivalence, (3)](GrowthEquivalence.md). Thus $G=(\log u)^{2+o(1)}$. Take $S$ the least sufficiently high power of $b$ with $W=VS\ge4G$, so that $S$ induces an allowed rotation and $W$ is an integer power of $b$. For large $u$ we have $S\le B$ and $W=O(G)$.

Put $k=\lfloor t/S\rfloor$. If $x(t)<kW-G$, an entry into the excess over $kW$ in this clock interval is delayed past $U_0(I_u)$ even after subtracting $kS$. The excess has coefficient $a$ and entry height at most $I_u$. Thus it remains $O(I_u)$, restoring a gap greater than $G$ at the next boundary. Iteration to $B$ contradicts the hit since $B/S$ is integral and $(B/S)W=L$. Hence $x(t)\ge kW-G$, giving (4). Bounded $u$ is covered by the one-step bound alone.

In the other direction, on the final $B/b$ units of the path,
$$
 z_u\ge Vu-O(1+\log(2+u)). \tag{5}
$$
For large $u$ choose the least power $B'=b^{h'-v}\ge u$. Thus $B'\le B/b$ and $h'=O(1+\log(2+u))$.

At the first reduction the excess on the last interval, whenever nonnegative, starts at $O(h)$ by (3) and the crossing bound. To pass to the next smaller interval apply (3) to **all** of these portions, including restarts, since the whole family has entry bound $O(h)\le H_{h-1}$. Iterating on the nested final intervals of lengths $B/b,B/b^2,\ldots,B'$ shows that on the last one each nonnegative excess over $L-VB'$ begins at $O(h')$. These statements concern inputs before the first hit and its output. At each reduction a nonnegative excess over a higher pivot lies on a nonnegative portion over the preceding pivot. On the last interval [LogarithmicError](LogarithmicError.md) gives the local upper line with error $O(h')$, and a negative excess already lies below that line. This proves (5). For bounded $u$ use $z_u\ge0$ before the hit.

For completeness (4) ensures that every sufficiently long passage from the stated floor actually contains this whole terminal range. If its starting time were after $B-B/b$, (4) at the start would give $L-1-H_h\le L/b+o(L)$, an impossibility.

## 3. A single inverse tree for each exact triple

Fix $\xi\in\mathcal P$, $\tau\ge0$ a multiple of $q$ and $w\ge0$. Set
$$
 C=1-q-a-Dv,\qquad z_\tau=-1-w.
$$
Consider the tree extending in **increasing** $u=\tau,\tau+q,\ldots$. Require $z_u\ge0$ for $u>\tau$ and
$$
 \begin{aligned}
 F(z_u)&=z_{u-q}-C+s(u-q) &&(u>\tau),\\
 u-z_u+a-q-1&\equiv 2^{-u/q}\xi\pmod M &&(u\ge\tau). \tag{6}
 \end{aligned}
$$
The inverse power uses the stable group. The possible next values form a finite set since $F(z)\ge z$ for $z\ge0$. The first equation follows by subtracting the exact update from $L-1$, using $s(L-1-z)=Dh-s(z)$ and $s(u-1)=s(u-q)+q-1$. The congruence uses $L\equiv B\bmod M$.

**Criterion.** The following assertions are equivalent.

1. The exact triple occurs for arbitrarily large $h$.
2. It occurs for all sufficiently large $h$.
3. There exists an infinite branch of (6) with $z_u\ge Vu-O(1+\log(2+u))$.
4. There exists an infinite branch of (6) with
$$
 z_{b^n}\ge V b^n-n^5
$$
for infinitely many $n$.

Indeed (1) implies (2) by nestedness. Arbitrarily long terminal words exist by Section 2. Their uniform bound (5) gives (3) by finite branching, retaining one initial segment at a time with arbitrarily long extensions. Assertion (3) implies (4).

Every finite branch of (6) automatically satisfies (4) of Section 2 at its positive-time nodes $u>\tau$. To see this, embed that finite word at an arbitrarily high matching pair $L,B$, setting $x(B-u)=L-1-z_u$ and $p=2^{-B/q}\xi$. The finitely many inputs then belong to $[0,L)$, the output is $L+w$, and the entry size is immaterial to (4) of Section 2.

Now assume assertion (4) of the criterion. For one of its large $n$ take $B=b^n$, $h=n+v$, $L=VB$. Use the branch at all clocks $t=B-u$ starting at $t_0=q\lceil n^4/q\rceil$ through $u=\tau$. For $u>\tau$ the automatic bound of Section 2 gives
$$
 z_u\le L-Vt_0+O(n^{2+o(1)})<L .
$$
Thus all inputs are nonnegative in the original coordinates. From $u=B$ to $u=B-t_0$ the absolute change of $z$ per step is $O(n)$ by (6) and the same automatic bound. The starting height $L-1-z_{B-t_0}$ is therefore $O(n^5)\le H_h$ eventually. This constructs the required exact passage, proving (1). $\square$

The first equation of (6) changes to $F(z_u)\ge z_{u-q}-C+s(u-q)$ for the upper rule. The equality in the inverse tree is essential for the one-step estimate in the last paragraph. The criterion does not give a stopping rule for existence of an infinite exact branch. In particular it does not establish that any particular exact triple occurs.

## 4. What can be excluded by a finite computation

Once the upper parameters and cutoff for (2) are certified, every absent triple at one such depth is absent thereafter. In particular an empty exact set at a certified depth rules out all first hits by the deadline from the stated floors at every higher depth. Conversely, equal sets at two successive depths do not by themselves establish that no later deletion is possible.

The [integer examples](verify_critical_passages.py) test prefix removal, terminal tagging and the inverse equation, including strides greater than one. They use sample coefficients and finite heights. They do not compute the unbounded thresholds or infer the existence of an infinite branch.
