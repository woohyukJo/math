# High carries and invariant laws of orbit digits

Let $b\ge2$, $D=b-1$, and $s=s_b$. This note gives a qualitative route to the moving-start problem. The only distribution that must be known in advance is the law of the starting digits together with a parameter. The argument applies to irrational slopes in [RealLines](RealLines.md).

## 1. The action on digits

Use the compact group $G=\varprojlim_j\mathbb Z/b^j\mathbb Z$. A point is an infinite string of digits, beginning at the units digit. Its Haar probability $m_G$ makes the digits independent and uniform. This description works for composite $b$ as well.

For an integer $h$ define
$$
 \phi(z,h)=\lim_{r\to\infty}\big[s((z+h)\bmod b^r)-s(z\bmod b^r)\big].
$$
For every $z$ outside the countable set of strings eventually zero or eventually $D$, every integer addition changes only finitely many digits. The limit stabilizes and, for fixed $h$, is locally constant there. On this set
$$
 \phi(z,h+k)=\phi(z,h)+\phi(z+h,k).
$$
We may assign arbitrary values on the exceptional set when using Haar measure. For calculations with a finite nonnegative integer $z$ and $z+h\ge0$, the limit also exists and equals $s(z+h)-s(z)$.

For $a\in\mathbb Z^n$ define a translation depending on the earlier components of the input by
$$
 t_i=a_i+\sum_{j<i}\phi(z_j,t_j),\qquad
 (S_a z)_i=z_i+t_i,\quad 0\le i<n. \tag{1}
$$
It is triangular. By induction and the identity for $\phi$, $S_a S_c=S_{a+c}$. Successive translations of uniform coordinates by amounts determined by earlier coordinates preserve product Haar probability. We will also use (1) with the last coordinate retained only modulo $b^r$. For this we need the digit differences only in the preceding coordinates.

The formula arises directly from $T_d(x)=x+s(x)+d$. If the initial point is changed by $h$ and the drift by $k$, the two lists of iterates are related by (1) with $a_i=h+ik$. This follows by subtracting the two recurrences and summing the differences of the digit sums. It is exact whenever both lists consist of nonnegative integers.

## 2. An invariant-density lemma

Let $(\Omega,\nu)$ be a probability space with an invertible probability-preserving transformation $R$. Let $a(\omega)$ be a measurable integer vector. On $\Omega\times G^n$ use
$$
 U(\omega,z)=(R\omega,S_{a(\omega)}z),\qquad
 \lambda=\nu\times m_G^n .
$$
The transformation preserves $\lambda$. Suppose
$$
 h_q(\omega)=\sum_{j=0}^{q-1}a_0(R^j\omega),
 \qquad |h_q|\longrightarrow\infty\quad\text{in probability}. \tag{2}
$$

**Lemma.** Every integrable $U$-invariant function for $\lambda$ depends only on $\omega,z_0$, up to null sets.

For $0\le i<n$ write $e^{(i)}$ for the vector zero before $i$ and one from $i$ on. We prove the following step. If the shifts in coordinates before $i$ vanish identically, and (2) holds for coordinate $i$ instead of zero, then an invariant function is also invariant under $(\omega,z)\mapsto(\omega,S_{D e^{(i+1)}}z)$ for $i<n-1$.

**Proof of the step.** Write $f=f\circ U$ and approximate it in $L^1(\lambda)$ by a function $g$ depending on $\omega$ and just the first $r$ digits of each coordinate. Such functions are dense by the generating cylinder sets. The $q$-th power uses the sum of the $q$ shift vectors by (1). Fix $\omega$ and write $h$ for the sum in coordinate $i$. When $|h|\ge b^r$, let $b^{L-1}\le |h|<b^L$, so $L-1\ge r$.

For $h>0$ impose digits $(D,0,0)$ at positions $L-1,L,L+1$ of $z_i$, and replace the middle digit by $D$. Denote this partial map by $P$. Addition of $h$ carries into position $L$ in both inputs. At the two positions starting at $L$ its digit sum change was 1, and after the replacement it is $1-D$. No further digit is affected by that carry. For $h<0$ use the complemented digits $(0,D,D)$ and replace the middle digit by zero. Subtraction now borrows, and the change in the digit sum difference has the opposite sign.

The map $P$ is a measure-preserving bijection of its defining cylinder onto another, leaving $\omega$ and the first $r$ digits fixed. On its domain $E$ we have
$$
 g\circ P=g,\qquad
 g\circ U^q\circ P=g\circ V_{-\operatorname{sgn}h}\circ U^q,\qquad
 V_\pm(\omega,z)=(\omega,S_{\pm D e^{(i+1)}}z).
 \tag{3}
$$
Indeed in coordinate $i$ the two outputs still agree in their low digits, and in every later coordinate the change introduced in (1) is exactly the additional shift $\mp D$ followed by the feedback from the intervening changed digits. This proves the second identity using (1), including all the later carries.

Write $\epsilon=\|f-g\|_1$. Invariance gives $\|g\circ U^q-g\|_1\le2\epsilon$. Applying this once on $E$ and once on $P(E)$ gives
$$
 \int_E |g\circ V_{-\operatorname{sgn}h}\circ U^q-g\circ U^q|\,d\lambda
 \le 4\epsilon .
$$
For fixed $\omega$ with $|h|\ge b^r$ the input cylinder has probability $b^{-3}$. Under $U^q$ the coordinates before $i$ are unchanged, the low $r$ digits of coordinate $i$ remain uniform, and all later coordinates have independent Haar law even conditional on all the earlier ones. This last point follows from triangular translation of the unrestricted later coordinates. The integrand can see no other digits at or below coordinate $i$, because $V_\pm$ is the identity there and uses no feedback from there. Therefore its integral in this fiber equals $b^{-3}$ times
$$
 \int |g(R^q\omega,S_{D e^{(i+1)}}z)-g(R^q\omega,z)|\,dm_G^n(z).
$$
The fiber integral is unchanged if the sign is reversed, by substituting the inverse transformation. By (2), invariance of $\nu$ and absolute continuity of the integral of this fixed integrable function, omitting the other fibers costs $o(1)$ as $q\to\infty$ at fixed $g$. Thus $\|g\circ V_+-g\|_1\le4b^3\epsilon$. Taking approximations with $\epsilon\downarrow0$ proves the step.

Beginning at $i=0$, repeat with $R$ the identity and the newly obtained constant shift $D e^{(i+1)}$, which satisfies the required divergence. This gives invariance under all $S_{D e^{(i)}}$, $1\le i<n$. The last one adds $D$ to the last coordinate alone. Its multiples are dense in $G$ since $\gcd(D,b)=1$. Equivalently, conditional expectations on any finite number of its digits are invariant under a cyclic permutation of all residues. This removes dependence on the last coordinate. Repeat downwards to remove every coordinate except $z_0$. $\square$

## 3. From a first marginal to the complete law

**Theorem.** Suppose a probability law $\xi$ on $\Omega\times G^n$ has base marginal $\nu$ and its first projection $(\omega,z_0)$ is absolutely continuous with respect to $\nu\times m_G$. Assume (2) and stationarity under (1) with the base update $R$. Then
$$
 \xi=\xi_{(\omega,z_0)}\times m_G^{n-1}. \tag{4}
$$
It suffices to have stationarity of each projection to the base and a prefix of the coordinates, with the last coordinate of that prefix only tested modulo arbitrary powers. In these tests the shift on the last coordinate needs no digit difference at that coordinate.

**Proof.** Induct on the length of the prefix. Assume its first $j$ coordinates (numbered from zero) and the base have an absolutely continuous joint law, with $j\ge1$. Retain coordinate $j$ only modulo $b^r$. The resulting joint law is absolutely continuous with respect to the product of $\nu$, Haar measure on the first $j$ coordinates and uniform measure on this finite set. Indeed each finite slice is bounded as a measure by the preceding marginal. All digit differences used in the update are defined almost surely, including under the given law.

The transformation on this factor is invertible modulo null sets and product-measure preserving. Its stationary density is invariant. Lift the density to $\Omega\times G^{j+1}$ by ignoring higher digits of coordinate $j$. The lemma shows it depends only on the base and coordinate zero. Its dependence there must be exactly the first marginal density by integration. This holds at every $r$, proving the induction by cylinder sets. $\square$

## 4. Passing to limits of actual trajectories

In our applications $\Omega$ is a point or the circle, $R$ is continuous, and the bounded integer shifts $a_i$ are locally constant except on a null set in the base. Consider averages of consecutive samples in which the update to the next sample agrees with (1), apart from a fraction tending to zero. At the finite samples use actual digit sums, including at eventually zero strings. Suppose a subsequence of these averages converges weakly, with the required first marginal. Then the induction of Section 3 applies to that limit.

Indeed assume the earlier coordinates already have the asserted law. In a test of the next coordinate modulo a fixed power, the transformed test function is continuous except on a set of limiting measure zero. Each digit change at an earlier coordinate is locally determined once the carry stops. Assign $\phi$ its stabilized value wherever that limit exists, so the same local rule agrees with the finite samples. The remaining discontinuities are contained in the exceptional base set and the eventually constant strings at earlier coordinates. The weak convergence criterion for bounded functions continuous almost everywhere now permits passing the update to the limit. The discrepancy of the two sample averages tends to zero by shifting the summation index by one. Thus the finite-coordinate law is stationary as needed. This argument makes no initial assumption of absolute continuity in the last coordinate.

The [finite checks](verify_carry_action.py) compare (1) with actual trajectories, verify composition and test the signed digit replacement in (3). The invariant-law argument is independent of these checks.
