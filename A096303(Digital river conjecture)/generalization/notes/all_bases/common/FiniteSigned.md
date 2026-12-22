# Descending to a finite set of signed outputs

We give a common argument for the signed inductions with different clock steps. The outcome is conditional on local comparison tests. A starting calculation with one output per phase can improve the bound, but **finiteness requires no such starting calculation**.

Use $b\ge3$, $D=b-1$, $m$ its odd part, $q\mid b$, $F(x)=x+s_b(x)$, $\rho(i)=s_b(qi)$ and $L_n=b^n/q$. Let $\mathcal P$ be a set of phases modulo $m$ stable under multiplication by $2^{L_s}$. Let $c$ be an integer. We make the following assumptions.

* The [finite exit test](FiniteExit.md) at $c$ succeeds with word length $S=b^s$, phases $\mathcal P$ and constants $I,R$. Use even higher multiples as in its conclusion.
* The [bounded and lag tests](FiniteBounds.md) succeed with the same $c,\mathcal P$. The lag test here only restricts inputs at clock values divisible by $S$.

One can also use the conclusions of these tests directly. If a stronger restriction is imposed in the lag test, a final uninterrupted segment remaining below the target must satisfy that restriction. This is how the additional starting clocks in the individual decimal proofs are used.

## 1. Output sets

Set
$$
 C=2-q-c,\qquad U(K)=L_{\lfloor K/(2D)\rfloor},\qquad
 W(K)=b^{\lfloor K/(5D)\rfloor}.
$$
For sufficiently large $K$ with $K\equiv q\epsilon-1\bmod m$ and $\epsilon=0,1$, read the remaining **step count** $t$ down to zero using
$$
 y'=\begin{cases}
 F(y)+C-\rho(t-1),&y\ge0,\\
 y+K+C-s_b(-1-y)-\rho(t-1+\epsilon),&y<0.
 \end{cases} \tag{1}
$$
The congruence
$$
 \chi=2^t(y-qt+C+2q)\pmod m
$$
is preserved. Write $\mathcal O_\epsilon(K,\chi)$ for the set of outputs from the inputs of that phase with $|y|\le W(K)$ at $t=U(K)$. Use only $\chi\in-\mathcal P$. Let $r_\epsilon(K)$ be the sum of these cardinalities over $\chi\in-\mathcal P$. The sets at different phases are disjoint because the common final time is zero.

**Theorem.** Fix $0<\beta<1/2$. Put $P=b^k$, $T=DP$ and let
$$
 K=T+\lambda,\qquad -P^\beta\le\lambda\le Dk/2,\qquad
 \lambda\equiv q\epsilon-1\bmod m .
$$
For all sufficiently large $k$,
$$
 |\mathcal O_\epsilon(K,\chi)|
 \le
 |\mathcal O_0(Dk-1,\,2^{-D L_{k-1}}\chi)| . \tag{2}
$$
In particular $r_\epsilon(K)\le r_0(Dk-1)$. If each set on the right is a singleton, then at fixed $k,\chi$ the actual larger output is the same for every permitted $\lambda,\epsilon$.

## 2. Size bounds and local formulas

Fix $\beta<\gamma<1/2$ and put $H=\lceil P^\gamma\rceil$. All constants in the estimates below may depend on the fixed base, clock step, coefficient and test parameters. In the first $L_{\lfloor K/(4D)\rfloor}$ updates the states enter
$$
 [-K/2-|C|,K+|C|] .
$$
Indeed the positive cost is at least $K/4-O(1)$ by complementation, both costs are at most $K/2$, and the digit sums at magnitudes up to $W(K)$ are at most $K/5+D$. From above the loss is at least $K/40$, and from below the gain is at least $K/4$, for large $k$. This leaves ample time for entry since $W(K)=o(L_{\lfloor K/(4D)\rfloor})$. Neither entrance jumps over the interval. It is invariant in this first segment, and the lower bound persists.

Use $z=y-T$ and $v=T-1-y$. While $0\le z<P$, $z$ has reverse coefficient $D+C$. After the initial reduction the initial upper excess is at most $Dk/2+O(1)$, and entries from below are at most $Dk+O(1)$ by $s_b(y)\le Dk+D-1$ for $0\le y<T$ and the negative-branch formula. By Section 1 of FiniteExit the peak satisfies
$$
 z\le Dk+o(k)<P, \tag{3}
$$
justifying the coordinate by first crossing. In the last $(2b-1)L_k$ updates, with two extra preceding steps, the costs are at most $Dk+O(1)$. Thus negative inputs return to the nonnegative side in one step. By the preceding cost, every negative input in the stated final region has magnitude at most $Dk+O(1)$.

Use successively
$$
 t=t_0-i,\qquad t_0=(2b-1)L_k,\ bL_k,\qquad 0\le qi<T.
$$
Both words have $\rho(t-1)=Dk+D-q+1-\rho(i)$. In fact for $qi=lP+r$, $0\le l<D$, $0\le r<P$, the leading prefixes of $q(t-1)$ are $2b-2-l$ and $b-1-l$, both of weight $D-l$. The common suffix $P-q-r$ has weight $Dk-q+1-s_b(r)$. Consequently
$$
\begin{array}{rl}
0\le v<T:&v'=F(v)+c-\rho(i),\qquad v-qi+c-q\equiv-2^{i-t_0}\chi\pmod m,\\
y<0:&v'=-\lambda-C+F(-1-y)+\rho(t-1+\epsilon),\\
z\ge0:&z'=F(z)+1-c-Dk+\rho(i).
\end{array} \tag{4}
$$
The first line uses $qt_0\equiv1\bmod m$, and the local phase belongs to $\mathcal P$ since $k\ge s$. Every fresh interior entry is at most $H$, using $\lambda\ge-P^\beta$. At the end of either word $y\ge\min(0,C-1)$ since the final positive-branch cost is 1.

By (3) of FiniteBounds, late interior entries at $qi\ge J=O(H^2)$ stay $O(H)$. Here and below take the sufficient threshold provided by that result. We have $kJ=o(P)$.

## 3. The first word supplies a gap

If present at the end, the last uninterrupted interior segment must have $v<qi$ at all inputs with $S\mid qi$. A nonnegative excess at a positive aligned clock would force an upper exit through $T$ by FiniteExit. At zero the only alternative is a short lower exit, which would also interrupt the segment.

Put $Q=P/b$. If this segment starts during the last $Q$ clock units it is late. Otherwise subtract $T-Q$ from clock and state on those units. Since $T-Q=(Db-1)Q$ is divisible by $S$, the excess starts absent by lag. Its fresh crossings have size at most $D(k-1)+|c|+q+2$ by the digit bound below this pivot. The original larger floor $H$ lies below the pivot. The upper comparison on the excess has coefficient $c$, the same lag tests and a phase in $\mathcal P$. The lag conclusion of FiniteBounds gives
$$
 v_{\rm end}\le T-Q+Q/2 .
$$
Thus every interior start of the second word has gap at least $Q/2$ to $T$ for sufficiently large $k$.

## 4. The second word supplies a small state

If the second word starts in the interior, apply the exit conclusion at index 0. If an allowed short negative output $v_j<0$ occurs, its magnitude is bounded by a constant and $j\le I-1$. The third line of (4) gives a new interior entry $Dk+O(1)$ at index $j+1$. This is above $R$ and hence forces upper exit.

If $z\ge0$ initially, use (3) and the last line of (4). A surviving first excess is $o(k)$, so entry at index 2 is $Dk+o(k)$. Entry at 1 is covered by the test with the same treatment of a possible short negative output. Finally if $y<0$ initially, it has bounded size. The reset at index 1 either enters the interior or leaves an excess at most $Dk/2+O(1)$, giving an entry at index 2 of size at least $Dk/2-O(\log k)$. All these entries are below $H$ and therefore far from $T$.

Thus an upper exit of $v$ occurs. The exit is late: the initial gap was at least $Q/2$ or the entering value was at most $H$, and each interior step gains at most $Dk+O(1)$. All resets and later fresh entries are late. It follows that at $t=L_k$ we have either $y<0$ of bounded size, $z\ge0$, or $0\le v=O(H)$.

## 5. A copy independent of the perturbation

On $t=L_k-i$, $0\le qi<P$, an initial negative input returns in one step. When $0\le v<T$ the update has coefficient $c-D$ and the phase still belongs to $\mathcal P$. With the linear bound of FiniteBounds and (3), $|z|=O(H)$ throughout this interval after the first step. This excludes any further exit through $T$.

Set $K'=Dk-1$, $U'=U(K')$, $t_*=D L_{k-1}$. For $t=t_*+u$ with $1\le u\le2U'$ we have $\rho(t-1)=D+\rho(u-1)$. Since $y=T+z>0$, the identities
$$
 s_b(T+z)=\begin{cases}
 D+s_b(z),&0\le z<P,\\
 Dk+D-1-s_b(-1-z),&-P\le z<0
 \end{cases}
$$
give exactly (1) on $z$ with data $(K',0)$, constant $C$ and clock $u$. Its phase is $2^{-t_*}\chi$ since $T\equiv qt_*\equiv0\bmod m$. This lies in $-\mathcal P$ when $k-1\ge s$.

During the first $U'$ steps of this copy the clock costs are at most $Dk/2+O(1)$ and $s_b(-1-z)\le D\gamma k+O(1)$ on the negative side. Thus the negative gain is at least $D(1/2-\gamma)k-O(1)$. This removes every old negative run since $H=o(U')$. Each new negative entry has size $O(k)$ and positive states already satisfy (3). At $u=U'$ the magnitude is therefore at most $W(K')$.

The copy gives the cardinality bound (2) at $t=t_*$. All subsequent steps act on $y>0$ and use the same rule independently of $\lambda,\epsilon$. This proves the stronger assertion about singleton sets as well. $\square$

## 6. Consequences and effectivity

With $\epsilon=0$, $\lambda=-1$, the sum $r_0(Dk-1)$ cannot increase when $k$ is replaced by $b^k$, once $k$ is sufficiently large. In particular along any such tower it eventually stabilizes at an integer. A single finite starting computation at a sufficiently large $k$ bounds the counts at every subsequent level, with no requirement that a singleton already occurs. If the initial count is $|\mathcal P|$, then each phase has one output at every later level since every prescribed residue occurs within the input interval.

All size requirements can be made effective. For example use $\beta=1/4$, $\gamma=1/3$ for a fixed bounded list of perturbations. Replace (3) by the effective bound $z\le5Dk/4$ of FiniteExit for large $k$. This still gives entry at index 2 above $R$, since a surviving first excess is then at most $Dk/4+O(\log k)$. In FiniteBounds one may take the peak $(b+1)H$ past its effective cutoff. The return length there is $b^{2\lceil\log_b H\rceil+K_0}$ with fixed $K_0$, so $J\le b^{K_0+2}H^2$. Every remaining comparison of sizes follows by a polynomial times $b^{-\delta k}$ tending to zero for fixed $\delta>0$, or by the initial reduction inequality in $K$. Each inequality can be enforced for the whole tail by bounding the successive ratios. No bound on the time of stabilization is inferred.

See [FiniteReduction](FiniteReduction.md) for the application to meeting classes.
