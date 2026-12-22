# Finite bounds for the increasing clock

Use $b\ge3$, $D=b-1$, $q\mid b$, $s=s_b$, $F(x)=x+s(x)$ and $t=qi$ as in [FiniteExit](FiniteExit.md). Put $L_j=b^j/q$ and let $m$ be the odd part of $D$. A comparison at coefficient $a$ has
$$
 x'\le F(x)+a-s(t),\qquad x-t+a-q\equiv2^i p\bmod m . \tag{1}
$$
The residue is required at every step. Negative outputs end a run. A floor $H$ permits starts and restarts at arbitrary clocks up to size $H$, with the required residue. A bound at an endpoint concerns a run present at that endpoint.

Fix $c\in\mathbb Z$ and a phase set $\mathcal P$ preserved by multiplication by $2^{L_s}$ for some $s\ge1$. In subscripts and exponents $s$ denotes this integer. In $s(t)$ it denotes the digit sum. All results here concern $p\in\mathcal P$. The aim is bounded growth at coefficients at most $c-1$, and a gap from the clock at coefficient $c$ for paths which have avoided the exit test.

## 1. One test for bounded growth

Take $r_0\ge\max(20,s,|c|+2)$ and put $H_0=b^{r_0}$. Make the following finite test on $0\le t<b^{4r_0+2}$.

**Bounded test.** For floor $H_0$ and $-Dr_0<a\le c-1$, require every peak to be at most $2b^{2r_0}$ and every final value at most $H_0$.

The comparison is finite even with arbitrary restarts: at each clock and phase retain the largest eligible output of (1) from the preceding ceiling or the floor. For $a\le-Dr_0$ the floor is invariant since $G(H_0)\le H_0+Dr_0$, with $G$ as in FiniteExit.

**Theorem.** Suppose the bounded test succeeds. For $r\ge r_0$ define
$$
 h(r)=\begin{cases}2r_0,&r=r_0,\\6r,&r>r_0,\end{cases}
 \qquad
 l(r)=\begin{cases}4r_0+2,&r=r_0,\\13r,&r>r_0.\end{cases}
$$
For every $a\le c-1$ at floor $b^r$ the peak is at most $2b^{h(r)}$, and the comparison returns to $b^r$ at every multiple of $b^{l(r)}$. For $a=c$ the same peak holds if all entries have $t\ge b^{l(r)}$.

**Proof.** On a block $t=j b^l+u$ of length $b^l$, $l\ge s$, the coefficient becomes $a-s(j)$ and the phase becomes $2^{jL_l}p\in\mathcal P$. Thus the test concatenates at depth $4r_0+2$ on the original clock for all $a\le c-1$.

For $r>r_0$ take the pivot $P=b^{6r}$. Put
$$
 r'=\max(r_0,\lceil\log_b(6Dr+|c|+2)\rceil),\qquad l=l(r').
$$
We have
$$
 r'<r,\quad b^r+(6Dr+|c|+2)b^l<P,\quad 2b^{h(r')}<P . \tag{2}
$$
For $r'=r_0$ use $l=4r_0+2$, $6Dr+|c|+2\le b^{r_0}$. Otherwise $r'\le4+\log_b r$ and $r>b^{r_0-4}$ suffice.

By (2) the first block of length $b^l$ cannot reach $P$. For a later block $j\ge1$ the excess over $P$ has upper coefficient $a+1-s(j)\le a$, with the same phase as in the preceding clock translation. An entry from below is at most $6Dr+|c|+2$ since $F(P-1)=P-1+6Dr$. Hence the induction hypothesis applies to every such block of the excess, returning to its own floor at each end. This gives the stated peak.

Before any positive multiple of $b^{13r}$, the last $P/q$ updates have cost at least $7Dr$ while the digit sum is at most $6Dr+1$. The loss per step is at least $Dr-c\ge2q$, sufficient for return including restarts. This completes the induction. At $a=c$ each later block of length $b^{l(r)}$ has a nonzero prefix, so the previous estimate applies without any position translation. $\square$

### A linear peak and a quadratic late-entry threshold

For arbitrary floor $H\to\infty$ the conclusion can be sharpened to
$$
 \text{peak}\le bH+O_{b,q,c,r_0}((1+\log H)^{16}). \tag{3}
$$
Both a sufficient return length at $a\le c-1$ and a sufficient late-entry threshold at $a=c$ are $O(H^2)$ in clock units.

Indeed take the least power $P=b^h$ above $H+(1+\log_b H)^{16}$. At a crossing into the excess use $r'=\max(r_0,\lceil\log_b(Dh+|c|+2)\rceil)$. The first $b^{l(r')}$ clock units gain at most $(Dh+|c|+2)b^{l(r')}=O((1+\log H)^{14})$. Thus all excess entries are late enough to remove a nonzero prefix as before. Their peak above $P$ is $O((1+\log H)^6)$, which proves (3).

For a return put $u=\lceil\log_b H\rceil$. The peak is at most $b^{u+2}$ for large $H$. The last $b^{u+2}/q$ steps before a multiple of $b^{2u+K}$ have cost at least $D(u+K-2)$ and state sum at most $D(u+2)$. Choose a fixed $K$ with $D(K-4)-|c|\ge2q$. This gives return, and the same block length works for late entry.

## 2. Two tests for lag

Fix $s_1\ge s$ and a set of clock residues modulo $b^{s_1}$ containing zero. A run is called lagging when every present input on these clocks satisfies $x<t$. One may take just the residue zero. If a stronger local exit theorem is available, additional residues may be used. For example, the [even decimal clock](../../../base10/notes/StrideExit.md) uses $0,2,4$ modulo 10. The estimates also hold if the lag test imposes a smaller ceiling on these same clocks, provided the extra restriction is invariant under simultaneous translations of clock and state by multiples of $b^{s_1}$.

For $n\ge1$ put
$$
 H_n=Dn+|c|+q+2,\quad
 r_n=\max(r_0,\lceil\log_b H_n\rceil),\quad
 J_n=b^{l(r_n)},\qquad
 \Delta_n=2(H_{n+2}+1)J_{n+2}.
$$
Choose $n_0\ge s_1+2$ sufficiently large that for all $n\ge n_0$,
$$
 H_{n+2}+2b^{h(r_{n+2})}+\Delta_n\le b^{n-1}/4. \tag{4}
$$
This is effective: the left side is bounded by an explicit fixed polynomial in $n$ using $b^{r_j}\le\max(b^{r_0},bH_j)$ and the definitions above. Compare it with $b^{n-1}/4$ until the exponential dominates and its growth factor exceeds that of the polynomial.

**Lag test.** For $n=n_0,n_0+1$ require every lagging comparison at coefficient $c$ and floor $H_n$ to satisfy
$$
 x_{b^n}\le b^n-\Delta_n .
$$
Only the inputs before the endpoint are restricted. Use (1) in the check, since a translated excess may satisfy only an inequality after a carry.

**Theorem.** Under the bounded and lag tests, this gap holds at all $n\ge n_0$. For $n\ge n_0+2$ one has the stronger bound
$$
 x_{b^n}\le b^{n-1}+2b^{h(r_n)}\le \tfrac12 b^n . \tag{5}
$$

**Proof.** Use strong induction. Take $Q=b^{n-1}$, $M=Q/b$. On $Q-M\le t<Q$ subtract $Q-M$ from both position and clock. At local clock zero the excess is absent by lag. The original floor is below the pivot. Every crossing into the excess has size at most $D(n-2)+c-1\le H_{n-2}$, using the digit bound at $(b-1)M-1$. The new phase belongs to $\mathcal P$, and the coefficient and lag tests are unchanged. Thus $x_Q\le Q-\Delta_{n-2}$ if present.

On $t=jQ+u$, $1\le j\le D$, use the nonnegative excess over $Q$. Its local coefficient is $c+1-j$. Injections are bounded by $H_n$. On $j=1$ the preceding gap delays the first crossing past $J_n$, since steps before it increase by at most $H_n$. A new original entry has an even larger gap. Therefore the late bound on that block and the bounded cases on the others give (5). More precisely the late bound on the first block returns to its own floor at the end, since the block length is a multiple of $J_n$. Condition (4) gives the required inequalities, completing the proof. $\square$

The two theorems explain why a bounded calculation at a single small floor and two checks for lag can control arbitrarily long words. They do not prove that a successful choice of the coefficient and the tests exists for an arbitrary base.
