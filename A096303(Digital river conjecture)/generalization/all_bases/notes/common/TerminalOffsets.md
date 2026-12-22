# Localizing all terminal offsets without a signed starting calculation

The aim is to put every possible output into a short interval with a common string of leading digits. We will do this twice. [MovableClock](MovableClock.md) places an adjustable carry immediately after the interval, and [RandomDrift](../rivers/RandomDrift.md) then identifies all outputs in each residue class. This provides an alternative to starting the signed inductions by explicitly merging the states at a small parameter.

Fix $b\ge6$, put $D=b-1=2^\alpha m$ with $m$ odd, and let $q$ be a proper positive divisor of $b$. Write $s=s_b$, $F(x)=x+s(x)$, $\rho(i)=s(qi)$ and $L_n=b^n/q$. The increasing clock value is $qi$ and the step count is $i$.

## 1. The input estimates

For a set $\mathcal P$ of residues modulo $m$ assume $2^{L_n}\mathcal P=\mathcal P$ for all sufficiently large $n$. At a fixed coefficient $c$ use
$$
 w'=F(w)+c-\rho(i),\qquad
 p=2^{-i}(w-qi+c-q)\pmod m,\qquad p\in\mathcal P. \tag{1}
$$
The phase $p$ is constant. A run starting in $[0,E)$ is stopped at its first exit. We use the following estimates at all sufficiently large exponents $n$, with fixed constants in the estimates.

* **Early exit.** For $E=d b^n$, $1\le d\le D$, entries at indices 0 or 1 reach at least $E$ by clock $E$ or become negative by some fixed index $I-1$, where $I\ge2$. Entries of height at least a fixed $R$ at any index $0\le i\le I$ must take the upper exit. An early negative output has bounded magnitude since the coefficient and these indices are fixed.
* **Bounds.** At coefficients at most $c-1$ with the corresponding phase condition, entries of polynomial size in $n$ have polynomial peak while nonnegative. The same holds at $c$ for entries delayed beyond a sufficiently large polynomial in $n$. Both statements allow arbitrary fresh entries of the stated size, with the delay applying to every entry in the latter case.
* **Gap.** Use a checkpoint test on inputs to (1). A checkpoint forces upper exit through $E$ by clock $E$, without prior negative output. The test is invariant under translating clock and state together by sufficiently high multiples of a common power of $b$, and includes every nonnegative input at clock zero on the required phases. For a run with no checkpoints, entries at most $Dn+c-2$ give an endpoint at most $(1-\eta)b^n$ at clock $b^n$ if present, for some fixed $\eta>0$. This last estimate also applies to separate nonnegative portions starting by a crossing from below.

The gap condition can be relaxed at clock zero if the exceptions all leave through the lower end at bounded indices, as long as the translated excess in Section 3 starts absent. In the applications here the indicated checkpoints suffice. Only the exact updates are needed for applying the exit statements. An upper comparison with the same phase is enough for a peak or gap bound, if that bound has been proved for such comparisons.

We will use the unrestricted reverse peak $R_a(H)=H+o(H)$ for fixed $a$ from [FiniteExit](FiniteExit.md), Section 1. It reads decreasing clock costs $\rho(t-1)$, allowing entries up to $H$ at any step.

## 2. A fixed added constant

Put
$$
 C_0=2-q-c,\qquad U(K)=L_{\lfloor K/(2D)\rfloor},\qquad W(K)=b^{\lfloor K/(5D)\rfloor}.
$$
For a fixed integer $C\ge C_0$ consider the decreasing **step** count $t$ and the update
$$
 y'=\begin{cases}
 F(y)+C-\rho(t-1),&y\ge0,\\
 y+K+C-s(-1-y)-\rho(t-1+\epsilon),&y<0 .
 \end{cases} \tag{2}
$$
Here $\epsilon\in\{0,1\}$ and $K\equiv q\epsilon-1\bmod m$. The phase $\chi=2^t(y-qt+C+2q)\bmod m$ is unchanged.

**Localization lemma.** Put $N=b^k$, $T=DN$, and take $K=T+q\epsilon-1$. For sufficiently large $k$, start (2) at $t=U(K)$ with $|y|\le W(K)$ and $\chi\in-\mathcal P$. Then at $t=U(Dk-1)$ the coordinate $z=y-T$ lies within $W(Dk-1)$ of zero. Throughout the remaining steps it follows (2) with parameters
$$
 K'=Dk-1,\qquad \epsilon'=0,\qquad C'=C+D
$$
and the same phase. If $C+D\ge0$, then at time zero
$$
 0\le z\le Dk+o(k). \tag{3}
$$

**Proof.** First use the initial reduction of [FiniteSigned](FiniteSigned.md), Section 2. Its proof works at any fixed $C$: during the first $L_{\lfloor K/(4D)\rfloor}$ steps the positive cost is at least $K/4-O(1)$, both costs are at most $K/2$, and digit sums at the input magnitudes are at most $K/5+D$. This brings the states into $[-K/2-|C|,K+|C|]$, with the lower bound persisting.

As long as $0\le z<N$, the positive excess has reverse coefficient $C+D$ since $s(T+z)=D+s(z)$. Its initial ceiling after reduction and every injection from below are at most $Dk+O(1)$, using $s(y)\le Dk+D-1$ on $[0,T)$ and $K-T=O(1)$. The reverse estimate yields $z\le Dk+o(k)<N$, validating this range. In the final portion of any fixed multiple of $N$ steps each negative $y$ returns to the nonnegative side in one step, since the costs are at most $Dk+O(1)$ and $y\ge-K/2-|C|$. Including two preceding steps shows that all negative inputs there have magnitude at most $Dk+O(1)$.

## 3. The two active words

Let $E_0=C-C_0$. Choose $M+1$ least with $s(M+1)=E_0+1$. If $E_0=Dj+a$ with $0\le a<D$, then $M+1=(a+2)b^j-1$ by filling the lowest digits first. Hence $s(M)=E_0$ and $s(w)\le E_0$ for $0\le w\le M$.

Use successively
$$
 t=t_0-i,\qquad t_0=(bM+2b-1)L_k,\ (bM+b)L_k,\qquad 0\le qi<T.
$$
For $qi=lN+r$, $0\le l<D$, $0\le r<N$, the high prefixes of $q(t-1)$ are $b(M+1)+D-1-l$ and $bM+D-l$, both of weight $E_0+D-l$. Therefore $\rho(t-1)=Dk+E_0+D-q+1-\rho(i)$. With $v=T-1-y=-1-z$ the updates are
$$
 \begin{array}{rl}
 0\le v<T:&v'=F(v)+c-\rho(i),\quad
 v-qi+c-q\equiv-2^{i-t_0}\chi\bmod m,\\
 y<0:&v'=T-K-C+F(-1-y)+\rho(t-1+\epsilon),\\
 z\ge0:&z'=F(z)+1-c-Dk+\rho(i).
 \end{array} \tag{4}
$$
The local phase belongs to $\mathcal P$ since $t_0$ is a multiple of $L_k$. Every new interior entry from the other two cases has size $O(k)$. At either endpoint $y$ is at least $\min(0,C_0-1)$ by the last positive-branch cost.

If the first word ends in the interior, the last uninterrupted interior segment has no checkpoint by the exit property. If it starts in the last $Q=N/b$ clock units, it is late, hence polynomially bounded. Otherwise subtract $T-Q=(Db-1)Q$ from state and clock on these units. A nonnegative excess at the beginning would be a checkpoint. Crossings from below inject at most $D(k-1)+c-2$ by the digit bound at $T-Q-1$. In detail the weight of the clock prefix $Db-1$ cancels and the preceding prefix has weight one less. The translated updates on the excess are exact since $0\le v-(T-Q)<Q$. The gap estimate gives
$$
 v_{\rm end}\le T-Q+(1-\eta)Q=T-\eta Q .
$$
Thus every interior start of the second word has a gap of order $N$ to $T$.

An interior input at the start of the second word uses the early exit at index zero. If $z\ge0$ initially, the upper bound in (3) already proved gives entry by index 2. A surviving first excess is $o(k)$, so an entry at index 2 has size $Dk+o(k)$. If $y<0$ initially, its bounded magnitude gives an interior entry at 1 or a bounded excess there by (4), again giving a large entry at 2. A short lower exit at any allowed index $j\le I-1$ leaves a bounded $z\ge0$ and re-enters at $j+1$ with height $Dk+O(1)$ by (4). This time the upper exit is compulsory.

Since every gain in the interior is at most $Dk+O(1)$, all these upper exits are late. The later interior portions, including resets after a negative $y$, are polynomially bounded. At $t=(bM+1)L_k$ the possibilities are a bounded negative $y$, a nonnegative $z$, or a polynomially bounded $v$ in the interior.

## 4. The remaining prefixes

For $t=(l+1)L_k-i$ with $0\le qi<N$, $l=bM,\ldots,0$, the interior coefficient is
$$
 c_l=s(l)-C-D+2-q = c+s(l)-E_0-D .
$$
The new phase in (1) is $-2^{-(l+1)L_k}\chi\in\mathcal P$. We have $s(l)\le E_0+D$. Equality requires $l=bw+D$ with $s(w)=E_0$. In that case group the $D$ prefixes $bw+D,\ldots,bw+1$. This is another word of the second kind in (4), with the same argument for a late exit from a polynomially bounded interior start or from either of the exterior possibilities.

Each ungrouped prefix has coefficient at most $c-1$ on the interior. It takes a polynomial bound to another polynomial bound, including all fresh interior entries. A bounded negative $y$ after a group gives a reset in one step. These bounds exclude a further exit through $T$ within any ungrouped block. The number of prefixes depends only on the fixed parameters. Thus on the final block $t=L_k-i$ after its first step we have $|z|$ polynomial in $k$.

In particular $y>0$ there. For $z<0$ use $s(T+z)=Dk+D-1-s(-1-z)$ and for $z\ge0$ use $s(T+z)=D+s(z)$. This gives precisely the indicated smaller word, and its phase is unchanged since $m\mid D$. The polynomial bound suffices at $U(Dk-1)$. For the endpoint, use a polynomial number of final steps exceeding the bound on $|z|$ by a factor of $k$. During these steps the clock costs are $O(\log k)$. A negative $z$ gains $Dk-O(\log k)$ per step and every new negative entry has size $O(\log k)$. Hence an old negative run ends and any new one returns immediately. The last positive-branch input cannot become negative if $C+D\ge0$. This proves (3). $\square$

## 5. Two descents suffice

Let $l\to\infty$, $k=b^l$, $h=b^k$, and take $K=Dh+q-1$, $\epsilon=1$. With $C\ge C_0$, $C+D\ge0$, every output in the lemma belongs to
$$
 [A,A+Dl+o(l)],\qquad A=D(h+k). \tag{5}
$$
Apply the result first at exponent $k$ and then at exponent $l$. The second added constant is $C+D$, so it still satisfies the hypotheses. In particular every initial phase in $-\mathcal P$ is allowed. Both applications use estimates at exponents tending to infinity. There is no induction extending down to a prescribed small exponent.

Since $b^l=k$ divides $A$, removing $A$ preserves all first differences of $F$ on this interval for large $l$. If $J$ is comparable to $b^h$, then
$$
 A+Dl+o(l)<\sqrt J,\qquad
 l=o\big((\log\log J)^{1/14}\big).
$$
Indeed $\log\log J=k\log b+O(1)$ and $k=b^l$. It follows from the corollary of RandomDrift that almost every $d\in[J,2J)$ merges every residue class modulo $m$ in (5) at a common time, even if $d$ is restricted to one prescribed residue class modulo $D$. This last assertion requires the offsets to be independent of $d$, as ensured by the next construction.
