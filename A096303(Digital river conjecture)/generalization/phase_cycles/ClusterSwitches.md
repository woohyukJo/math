# A digit switch at several starting positions

Fix $b\ge2$, $D=b-1$, $s=s_b$ and an integer $k\ge1$. We construct adjustable translations for [SimultaneousIntervals](SimultaneousIntervals.md). Let $n$ be large and put
$$
 e=\lceil\log_b(100n^3)\rceil+\lceil\log_2(n+1)\rceil,\quad
 N=b^e,\quad G=N^2,\quad S=N^{17}.
$$
For $k$ nonnegative integers $X_y$ assume that two disjoint blocks of $21e$ digits have identical pattern vectors. Thus each $X_y$ has matching strings in these positions, possibly different from the strings for another $y$.

**Lemma.** There is a set of eligible indices meeting every interval of $g_0=g_0(b,k)$ consecutive integers in $[1,n]$, depending only on the pattern vector, $b$ and $n$. For each eligible $j$ and each target $x\in[1,k]$, two assignments to the corresponding blocks of a drift $d$ preserve $d\bmod D$ and give
$$
 \begin{aligned}
 \Delta s(X_y+i d)&=0 &&(1\le i<j,\ 1\le y\le k),\\
 \Delta s(X_x+j d)&=D,\\
 \Delta s(X_x+i d)&=0 &&(j<i<2j,\ i\le n).
 \end{aligned} \tag{1}
$$
This holds for every choice of the other digits. For all $1\le i\le n$ no digits of $X_y+i d$ outside the two blocks change. Effects on disjoint pairs add and persist if any suffix lying below the blocks is removed.

## 1. The mixed difference

Use the construction of [ShiftedWindows, Section 2](ShiftedWindows.md). Write each repeated string as $a_y+G(C_y+S A_y)$ with $a_y,A_y<G$ and $C_y<S$. Use common lower and upper guards $v,V<G$ such that
$$
 (a_y+i v)\bmod G<G-n-1,\qquad (A_y+i V)\bmod G<G-n-1
$$
for all $i,y$. Each test excludes a fraction at most $(n+1+i)/G$ by the spacing of multiples of $i$ modulo $G$, so the union bound works. The carry into the block is at most $i$. The lower guard fixes the carry $z_{y,i}\le i$ into the middle at both copies. The upper guard fixes the outgoing carry independently of the middle. Processing the blocks in increasing order thus gives additivity.

For a power $P$ of $b$ with $N^3\mid S/P$, put $u_\pm=\lfloor u_*\rfloor\pm\Delta$. The two middle assignments are
$$
 (u_-+PN,\ u_++PbN),\qquad (u_++PN,\ u_-+PbN). \tag{2}
$$
Their sums coincide, proving the drift congruence. Consider the endpoints
$$
 C_y+i u_-+z_{y,i},\qquad C_y+i u_++z_{y,i}. \tag{3}
$$
If both are strictly between the same consecutive multiples of $P$, the mixed difference is zero. If they strictly straddle just one multiple $P a$ with $N^3\mid a$, it is $D$. Indeed digits below $P$ cancel. In the second case the two quotient increments end at $a+(S/P)(A_y+iV)+iN$ and $a+(S/P)(A_y+iV)+ibN$. Their orders of divisibility by $b$ are $e+\nu_b(i)$ and $e+1+\nu_b(i)$ since $i\le n<N/b$. The digit sum increment ending at $z$ is $1-D\nu_b(z)$, giving the stated sign. The unchanged digits above the guards cancel.

In both cases below take $j$ coprime to $b$ and to all primes at most $k$. For absence of a crossing it suffices that $C_y+i u_*$ have distance greater than $n(\Delta+2)$ from the multiples of $P$.

## 2. A separated target

Set $P=N^{12}$. Suppose the distance of $l C_x$ from multiples of $P$ exceeds $N^2$ for every $1\le l\le n$. Put $\Delta=N$ and
$$
 u_*=(aP-C_x)/j
$$
where $a/N^3$ ranges over the $j$ integers immediately after $\lceil C_x/(P N^3)\rceil$. Thus $P N^3/j\le u_*\le3PN^3$ and $0\le u_-<u_++PbN<S$. At $i=j$ the target straddles $Pa$. For $i\ne j$ multiply the distance test by $j$ and use separation at $|i-j|$. This works since $2jn(N+2)<N^2$.

For each $y\ne x$ at most one $i<j$ can fail the distance test over **all** choices of $a$. Indeed a failure forces $j C_y-i C_x$ within $jn(N+2)$ of a multiple of $P$. Two indices would violate separation at their difference. At that one index, any two bad choices satisfy $j\mid i(a-a')$, since $2jn(N+2)<P$. The bad fraction is at most $\gcd(i,j)/j\le1/(k+1)$ by our prime restriction. For $j=1$ there are no earlier indices. The union over $y$ leaves an admissible choice.

## 3. A rational target

Otherwise, as in ShiftedWindows, write
$$
 C_x=(p/q)P+\eta,\quad P=N^8,\quad |\eta|\le N^2,\quad
 1\le q\le n,\quad (q,b)=(p,q)=1,\quad N^3\mid p.
$$
Indeed a rational approximation to $C_x/N^{12}$ with denominator at most $n$ is available from the failed separation test. In its denominator the factor supported on primes of $b$ divides $N$ by the definition of $e$. Multiplying the fraction by $N^4$ gives the stated form.

For each $y$ look for a reduced fraction with denominator $Q_y\le n^2$ within $3n(N^3+2)/P$ of $C_y/P$. It is unique if present since distinct such fractions are at least $1/n^4$ apart. Whenever $Q_y\nmid q$, forbid one prime divisor of $Q_y/\gcd(Q_y,q)$ in $j$. Use these restrictions for all rational targets together.

Choose $\Delta=N^3$ and
$$
 u_*=\frac{q a-p}{q j}P,\qquad
 a=N^3\big(\lceil p/(qN^3)\rceil+t\big),\quad 1\le t\le j,
 \qquad \gcd(q a-p,j)=1 .
$$
For primes of $j$ dividing $q$ the condition is automatic. For the others $qN^3$ is invertible. Avoid one residue at each such prime by the Chinese remainder theorem, possible in $j$ consecutive choices. The same size bounds as in Section 2 hold. At the target $i=j$ the center differs from $Pa$ by $\eta$, so (3) strictly straddles $Pa$.

If a distance test fails, $C_y/P$ lies within $n(\Delta+2)/P$ of an integer minus $i(q a-p)/(q j)$. Since $q a-p$ is coprime to $qj$, its reduced denominator is
$$
 Q_y=\frac{q j}{\gcd(i,q j)} .
$$
In particular $Q_y\mid qj$. Our prime restrictions force $Q_y\mid q$, whence $j\mid i$. This excludes every $i<j$ and also every $j<i<2j$.

Finally the number of forbidden primes for all targets together is bounded by a constant $s_0=s_0(b,k)$. Inclusion-exclusion in any interval of length $g_0$ leaves at least $g_0 2^{-s_0}-2^{s_0}$ integers avoiding them all. Take $g_0=2^{2s_0+1}$. This proves the lemma. $\square$

See the integer checks for [one pattern](verify_unit_switches.py) and [several patterns](verify_cluster_switches.py). The interval bound on eligible indices follows from the argument above.
