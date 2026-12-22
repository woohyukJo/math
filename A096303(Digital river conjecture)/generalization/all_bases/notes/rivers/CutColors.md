# A one-step interval representing every earlier class

Write $D=b-1$, let $m$ be its odd part, $F(x)=x+s_b(x)$ and $T(x)=F(x)+e$, with $e\ge0$. Use nonnegative starts satisfying $x+e>0$. For a set $A$ of integers, let $\mathcal C(A)$ be the set of meeting classes of its permitted members. Different iteration counts are allowed. All intervals below contain integers.

The following is a local way to recover **every** class represented in a long prefix. The location of the short interval can be sampled without following any of the earlier paths. Two qualifications are important. The sampled interval must avoid abnormally large jumps from its left, and knowledge of all the classes in it is still necessary.

## 1. Statement

Let $I$ be an interval of $L$ consecutive nonnegative integers. Fix $0<\beta<1$ and suppose
$$
 \log_b(2+e+\max I)\le L^\beta .
 \tag{1}
$$
Take $n$ from [UniformWindows](UniformWindows.md) at length $L$, so $n\asymp_b(\log\log L)^{1/7}$. Put
$$
 t=\lfloor n^{1/4}\rfloor,\qquad H=\lfloor n^{1/3}\rfloor,\qquad K=H-m .
$$
Assume $L$ large enough that $K>0$. For $x\in I$ write $x_i=T^i(x)$.

**Theorem.** For a fraction $1-o(1)$ of $x\in I$, uniformly under (1), simultaneously for $0\le i<t$,
$$
 \boxed{\mathcal C([x_i+K,x_{i+1}-K])=\mathcal C([0,x_{i+1}]).}
 \tag{2}
$$
More precisely, for each permitted $y\le x_{i+1}$ its trajectory and the trajectory of some start in the shorter interval meet at or below $x_n+O_b(n\log(2n))$. This last bound is a bound on the **position** of a meeting, with no common time imposed on $y$.

There is also a version for a single phase $r=x+e\bmod m$. If $l$ is its doubling period then for the same choices of $x$ and $l\le j\le t$, $l\mid j$, the starts in phase $r$ in $[x+K,x_j-K]$ represent every class of this label seen at or before $x$.

## 2. Deterministic criterion

For $u\ge0$ put
$$
 E(u)=\max_{0\le v\le u}T(v)-T(u).
$$
It does not depend on $e$. Iterating the recurrence of [SparseBoundary, Section 1](SparseBoundary.md) gives
$$
 E(u)=\max\big(\{0\}\cup\{Dr-2-F(u\bmod b^r):\ \text{digit }r\text{ of }u\text{ is positive}\}\big).
 \tag{3}
$$
Directly, for $v<u$ fix the highest differing digit $r$. Keeping the common prefix, the largest $F(v)$ comes from the next lower digit at $r$ followed by all maximal digits. Its difference from $F(u)$ is the indicated expression.

Use these conditions on a path:
* $x\ge H+1$ and $x_{i+1}-x_i\ge 2K+m$ for $0\le i<t$.
* $E(x_i)\le H$ for $0\le i<t$.
* For all $0\le i,j\le t$, $|v|,|v'|\le H$, we have
$$
 T^{n-i}(x_i+v)=T^{n-j}(x_j+v')
 \quad\text{whenever}\quad
 2^{t-i}(x_i+v+e)\equiv2^{t-j}(x_j+v'+e)\pmod m .
 \tag{4}
$$

Fix $i<t$. If $y<x_i$ follow its orbit to the first point $z\ge x_i$. The last input was below $x_i$, so $z\le x_{i+1}+H$. For $x_i\le y\le x_{i+1}$ simply put $z=y$. If $z$ is outside the trimmed interval it is within $H$ of one of the two endpoints of the original interval. Its phase occurs in the first or last $m$ consecutive integers of the trimmed interval at that end. These integers lie within $K+m-1\le H$ of the same endpoint. By (4) at equal indices $z$ meets the representative thus chosen. This proves (2).

For the single-phase assertion, take a start of the given label at or below $x$. If it is $x$ it meets $x+m\lceil K/m\rceil$ by (4). Otherwise let $w<x$ be the last point before reaching or exceeding $x$. Choose $0\le a<l$ with $w+e\equiv2^a r\bmod m$. Compare $T^i(w)$ to $x_{a+i}$ for $0\le i\le j-a$. If it first exceeds the reference at some input time $i>0$, its excess is at most $H$ by (3) and the second condition. Its phase matches the reference, so it meets $x+m\lceil K/m\rceil$ by (4). If it never exceeds the reference, $T^{j-a}(w)$ lies in $[x,x_j]$ and has phase $r$. Use the same endpoint argument for the trims. The length condition ensures room in both cases.

These arguments work for first-exit colors at any boundary strictly beyond the meeting positions used in (4) and beyond $x_t+H$. The [finite models](verify_cut_colors.py) check the one-step criterion with first-exit colors.

## 3. A uniform count near high carries

For any $r\ge1$, any subset $A$ of residues modulo $B=b^r$ and any $i\ge0$,
$$
 \Pr_{x\in I}(x_i\bmod B\in A)
 \le 2^{i+1}\big((1+iDr)|A|+2(i+1)Dr\big)(B^{-1}+L^{-1}).
 \tag{5}
$$
Here there is no restriction on the location of $I$ or the drift. Partition $I$ into at most $L/B+1$ intervals of length at most $B$. On one such interval fix the successive quotients $\lfloor x_j/B\rfloor$ up to $i$ as in [UniformWindows, Section 1](UniformWindows.md). Specifically, at step $j$ the expression
$$
 x+j e+\sum_{a<j}s_b(\lfloor x_a/B\rfloor)
$$
has unit slope on each current interval. Its difference from $x_j$ is the sum of at most $j$ low digit sums, between zero and $iDr$. Split according to its quotient at $B$ and discard the final $iDr$ residues at each cut. This fixes the actual quotient, costs at most $2iDr$ points per current interval and at most doubles their number. On each final piece the expression at step $i$ must lie modulo $B$ in $A-[0,iDr]$, a set of size at most $(1+iDr)|A|$. Each such residue occurs at most once per piece. Summing the geometric bound for the discarded points and then summing over blocks gives (5).


We apply (5) three times. All probabilities are uniform under (1).

* For the length condition take $r=n$. Having $s_b(x_i)<2K+m$ requires at most $2K+m$ nonzero digits among the low $n$ digits. There are at most $(1+bn)^{2K+m+1}=\exp(o(n))$ such strings. Since $t=o(n)$, (5) and a union bound suffice. The initial condition $x\ge H+1$ costs at most $(H+1)/L$.
* If $E(x_i)>H$, some $r>H/D$ satisfies $x_i\bmod b^r<Dr$. For $r<R=\lfloor\log_b L\rfloor$, sum (5) with $|A|\le Dr$ and $L^{-1}\le b^{-r}$. The sum over all $i<t$ and these $r$ is $O_b(2^t(t+1)^2(H+1)^2 b^{-H/D})=o(1)$ since $t=o(H)$.
* For $r\ge R$ use $x_i\le2^t(\max I+e+1)$. Every contributing digit position is at most $L^\beta+O_b(t+1)$. Reduction modulo $b^R$ therefore puts all these exceptions in one initial interval of $O_b(L^\beta+t+1)$ residues. Applying (5) at $R$ and summing over $i$ gives $L^{\beta-1+o(1)}=o(1)$.

Finally $t\log(2n)+H=o(\sqrt n)$, so [FrequentIntervals, Section 1](FrequentIntervals.md) supplies (4) outside a set of probability $o(1)$. In its proof, every path with one allowed perturbation stays within $H+nD\lceil(9/4)\log_b n\rceil$ of the reference through time $n$. This gives the position bound in Section 1, including the case of an entry already inside the trimmed interval. This proves the theorem. $\square$

## 4. A moving-drift test using finite exits

Here $T_d(x)=x+s_b(x)+d$. Let $X=b^h$ and choose
$$
 1\le d\le X/8,\qquad
 h+1\le k\le \lfloor X/(4D)\rfloor,\qquad Q=b^k .
$$
For $0\le z<Q$, let $\phi_{d,k}(z)$ be the first point at or above $Q$ on the orbit of $z$ at drift $d$. Two starts have equal values of $\phi_{d,k}$ if and only if their paths meet up to and including their respective exits. The entire array is finite. Since $T_d(z)>z$, it can be computed backwards from $Q-1$ using $T_d(z)$ if that is at least $Q$, and the previously computed value at $T_d(z)$ otherwise.

Take $I=[\lceil X/2\rceil,X)$, use its length $L$ for the choices of $n,H,K$ above, and assume also $nd\le Q/4$. Set
$$
 W_d(x)=[x+K,T_d(x)-K].
$$
Suppose $q\ge2$ permitted orbits at a **fixed** drift $e$ on label $\mathcal R$ never meet one another. Then uniformly for the above parameters with $d>e$, for all but $o(X)$ points $x$ of $I$,
$$
 \#\{\phi_{d,k}(z): z\in W_d(x),\ z+d\bmod m\in\mathcal R\}\ \ge q .
 \tag{6}
$$
The exceptional set may depend on the parameters.

Take a prefix $U$ with $d-e$ units of digit sum packed into $\lceil(d-e)/D\rceil$ places and a nonzero units digit. Fill the low places with $D$ and put the remainder at the top, omitting it when zero. Put $Y=UQ$. Each selected orbit starts below $Y$ for large $h$. Since $s_b(U-1)=s_b(U)-1$ and every step below $Y$ has size at most
$$
 D(\lceil(d-e)/D\rceil+k)+e\le d+Dk+D < Q ,
$$
the last input before crossing $Y$ is in the preceding block. There the maximum step is $d-1+Dk$, so the first entry offset is less than $d+Dk<X/2$. Inside the block the local map is $T_d$, and the label is preserved since $Y+e\equiv d\bmod m$. The $q$ entries necessarily give different first exits at $Q$.

By the theorem with local drift $d$, at almost every $x\in I$ the first trimmed interval represents every entry. Its hypotheses hold, for instance with $\beta=1/2$. The meeting positions are below $Q$ because
$$
 X+n(d+Dk)+O_b(n\log(2n))\le (3/4+o(1))Q .
$$
Here $X\le Q/2$, $nd\le Q/4$ and $nk/Q=o(1)$ uniformly for the stated exponents. The digit bound up to $Q$ justifies the estimate by first crossing. This proves (6).

**One sequence sufficient for every fixed drift.** Set $d=h$, $k=h+1$. For each label $\mathcal R$ test whether the fraction of $x\in I$ for which
$$
 \#\{\phi_{h,h+1}(z): z\in W_h(x),\ z+h\bmod m\in\mathcal R\}=1
 \tag{7}
$$
has positive limit superior as $h\to\infty$. If it does for each label, the conjecture follows in this base for **all** $e$. Indeed $h>e$ eventually for any fixed counterexample, contradicting (6). The window has at most $1+(D+1)h$ members. The exit bound is $bX$. One can instead increase $k$ up to $\lfloor X/(4D)\rfloor$ to allow longer meetings.

There is a deterministic alternative to positive limit superior. For each label it suffices to find arbitrarily large $h$ with one $x\in I$ satisfying (7) and the one-step conditions of Section 2 for first-exit colors. Concretely require $x\ge H+1$, $T_h(x)-x\ge2K+m$, $E(x)\le H$, and within each radius-$H$ neighborhood of $x$ and $T_h(x)$ require all inputs of any one phase to have a common first exit. These two neighborhoods can be checked separately. The proof for $i=0$ in Section 2 needs no other conditions. This is a sufficient test. The existence of the required sequence has not been proved. A successful test at one height cannot settle the conjecture.
