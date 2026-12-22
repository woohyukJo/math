# Prescribing a time difference at one carry in every base

Let $b\ge2$, $D=b-1$, $m$ the odd part of $D$, $s=s_b$ and $T_e(x)=x+s(x)+e$. Fix $e\ge0$. Write $L=\lfloor J^{1/16384}\rfloor$ for an integer parameter $J\to\infty$.

**Theorem.** For every sufficiently large $J$ and every prescribed residue $\rho\bmod D$, one can choose $J\le d<2J$ and an integer $n$ with $2L<n\le 2J^{1/4096}$ as follows. For each $1\le r\le L$ there is a positive integer $Y=Y_r$ with $Y+e\equiv d\equiv\rho\bmod D$ such that, simultaneously for $1\le u\le L$ and $0\le v\le L$,
$$
 T_e^{n-r}(Y-u)=T_e^n(Y+v)
 \quad\Longleftrightarrow\quad
 \rho-u\equiv 2^r(\rho+v)\pmod m .
 \tag{1}
$$
Within either half of the interval, two starts have equal outputs at their designated time exactly when their difference is divisible by $m$.

In particular, let $g$ and $r$ be fixed positive integers. There are arbitrarily large $x$ with a meeting
$$
 T_e^i(x)=T_e^{i+r}(x+g)
$$
if and only if $\gcd(2^r-1,m)\mid g$. When this divisibility holds, the construction realizes **each** residue of $x+g+e$ modulo $m$ solving $(2^r-1)(x+g+e)\equiv-g\bmod m$. For $r=1$ it works for every gap, including gaps for which equal-time meeting is impossible.

These are statements about actual orbits at a fixed external drift. The location of the interval is chosen. The theorem does not assert that any previously specified pair of orbits enters such an interval.

## 1. Starting the compression at different clocks

We use a slightly stronger form of [PowerDrift](PowerDrift.md). With $d,n$ chosen there, allow a start at clock $k$ at any nonnegative position $w$ with
$$
 0\le k\le L+1,\qquad |w-kd|\le L^2.
$$
Then, for any two such inputs $(k,w)$ and $(k',w')$,
$$
 T_d^{n-k}(w)=T_d^{n-k'}(w')
 \quad\Longleftrightarrow\quad
 2^{n-k}(w+d)\equiv 2^{n-k'}(w'+d)\pmod m .
 \tag{2}
$$
The common final clock is essential here.

To verify the extension, denote the parameter called $L$ in PowerDrift by $\lambda=\lfloor\lfloor\log_b J\rfloor/4096\rfloor$, and retain that proof's notation $N=b^\lambda$, $d=PZ-U-C$ and $X_i=iPZ+z_i$. At clock $k\ge1$,
$$
 |z_k|\le L^2+k(U+C)=O_b(b^{\lambda/2}).
$$
For $k=0$, the first update gives the same estimate at clock 1 by $z_1=w+s(w)-U-C$. In these bounds $U+C=O_b(\lambda)$.

For completeness the exponent in the temporary bound of PowerDrift, Section 3, must also be enlarged. Use $|z_i|<b^{3\lambda/5}$ through clock $N+1$. Away from the exceptional indices the two branches in its equation (6) move toward zero by at least $D\lambda$ until reaching the invariant interval $[-C,11D\lambda]$. This holds because the relevant digit sums are at most $3D\lambda/5+O_b(1)$ and the ordinary additive term lies between $-C$ and $-2D\lambda+o_b(\lambda)$. A sign change lands in the invariant interval. Each exceptional step changes the height by $O_b(\lambda)$, with at most $b^{\lfloor\lambda/3\rfloor}\lambda^3$ such indices.

Hence the peak is $O_b(b^{\lambda/2}+b^{\lambda/3}\lambda^4)=O_b(b^{\lambda/2})$, proving the temporary bound by first crossing. The final $\lfloor b^{\lambda/2}\rfloor$ undisturbed steps suffice, since the number needed is $O_b(b^{\lambda/2}/\lambda+1)$. All admitted starts are present before that interval. Thus every input reaches the same bounded window at clock $N+1$ as in PowerDrift. Its remaining construction acts on the entire window and merges each residue class modulo $m$ at a single clock $n=N+O_b(\lambda^3)$. The shifted residue doubles on every step, proving (2). The slot choices are uniform in all the starting data. The time bounds on $n$ follow from the construction.

## 2. Using the carry

Choose any positive integer $U_0$ with $s(U_0)=d-e$ and $b\nmid U_0$. The repunit with $d-e$ ones is one choice. For a given $r$ take
$$
 \ell=\left\lceil\frac{rd}{D}\right\rceil,\qquad Y=U_0 b^\ell .
$$
On the upper side of $Y$ the identity
$$
 T_e(Y+w)=Y+T_d(w)
$$
holds for $0\le w<b^\ell$. For a point just below $Y$,
$$
 s(Y-u)=s(U_0)-1+D\ell-s(u-1).
$$
Consequently its **first** iterate is $Y+w$ with
$$
 w=d+D\ell-1-u-s(u-1)=(r+1)d+O_b(L).
$$
In particular it fits (2) at clock $k=r+1$. The upper start $Y+v$ fits at clock zero. All subsequent offsets are below $b^\ell$. Indeed $\ell\ge J/D$, while the initial offsets are $O(JL)$ and $n=O(J^{1/4096})$. Below $J^2$ the increment is $O_b(J)$, so a first crossing of $J^2$ is impossible during these steps.

For the lower input one physical step has already been taken, so the total step count is $1+n-(r+1)=n-r$. For the upper input the count is $n$. As $Y+e\equiv d\bmod D$, cancellation of the common factor $2^{n-r}$ modulo $m$ in (2) gives (1). The same argument compares two inputs on either side.

For the fixed-gap corollary, take $u=g$, $v=0$. The linear congruence for $\rho$ is solvable precisely under the stated gcd condition. Conversely, reducing any such meeting modulo $m$ gives the same congruence. Distinct exponents of a single permitted orbit give distinct positions, so once a meeting occurs its time difference is unique.

## 3. A larger set of incoming positions

The same choice works on a union of intervals. For $0\le j\le L$ allow $Y+jd+v$ with $0\le v\le L$, assigning the count $n-j$. For $0\le j\le r$ allow $Y-jd-u$ with $1\le u\le L$, assigning the count $n-r+j$. The latter first goes to
$$
 Y+(r+1-j)d+(D\ell-rd)-1-u-s(jd+u-1)
$$
since $jd+u<b^\ell$. This fits (2) at clock $r+1-j$ by the logarithmic digit bound. Thus for **any** two of these starts $X,X'$ with assigned counts $t,t'$, the exact criterion is
$$
 T_e^t(X)=T_e^{t'}(X')
 \quad\Longleftrightarrow\quad
 2^t(X+e)\equiv2^{t'}(X'+e)\pmod m .
$$
This supplies several timing choices around the same carry. A separate entrance argument would be needed to turn it into a criterion for arbitrary starts.
