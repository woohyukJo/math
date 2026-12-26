# The cost threshold at the third digit, uniformly over all cycles

Put $D=b-1$, $M=b^2$, $s=s_b$ and $F(x)=x+s(x)$. Choose any cycle $(d_i)$ of doubling modulo $D$, including the zero cycle, with representatives in $[0,D)$. Write $\alpha_i=d_i/D$ and let $\mu_b$ be the uniform probability measure on these fractions on the circle. Define
$$
 \Theta_b=\Theta(\mu_b)
$$
by [UnitRotation, Sections 2–5](UnitRotation.md). It uses only the distribution of the cycle. The period and denominator are unrestricted.

At a nonnegative integer clock $i$, consider nonnegative states until a negative output, using
$$
 x_{i+1}=F(x_i)+1-\delta-s(i),\qquad x_i-i-\delta\equiv d_i\pmod D. \tag{1}
$$
The equality preserves the phases. For upper or lower comparisons replace the equality by the indicated inequality, retaining the congruence at each step. A rotation of the phase list is arbitrary.

## 1. Statement

For each $\epsilon>0$ the following hold for **all sufficiently large bases**, simultaneously for every cycle and integer $|\delta|\le 2b$.

1. If $\delta/b\le\Theta_b-\epsilon$, the lower comparison ($\ge$) from clock zero and any
$$
 0\le x_0<b^3,\qquad x_0=\delta+d_0+Dn_0,\qquad n_0\ge0
$$
reaches at least $b^3$ within $C_\epsilon b^2$ steps, with no preceding negative output.
2. If $\delta/b\ge\Theta_b+\epsilon$, the upper comparison ($\le$) from any clock and any entry at most $200b$ stays below $b^3$ for its whole nonnegative duration. Fresh entries under the same bound are allowed. From a small entry at clock zero an uninterrupted run must end by clock $b^2$.
3. On this bounded side, from entries at most $b^r$, $r\ge3$, the peak is below $b^{3r}$, and at a clock $b^n$, $n\ge6r+4$, the value when present is at most $b^r$. The same upper bounds hold for every larger cost, with its own prescribed congruence in (1).

In particular take the least nonnegative representative $\delta+d_0+Dn_0$ with $n_0\ge0$ as the exact input. Outside the stated transition interval this gives a two-sided decision for reaching $b^3$. For any fixed nonzero rational doubling cycle as $b$ grows through the allowed bases,
$$
 \Theta_b<\theta,
$$
where $\theta$ is its two-digit threshold of [CycleThreshold](CycleThreshold.md). Thus costs strictly between these two constants, in units of $b$, give passage through $b^2$ but no passage through $b^3$ for the canonical small input $x_0=\delta+d_0$ when $\delta\ge0$. The strict inequality is proved in UnitRotation. No uniform positive lower bound for its size is claimed.

The first conclusion is a passage of **three** digit positions. [AllDepthThreshold](AllDepthThreshold.md) gives passage through all powers with a margin below a possibly smaller limiting threshold. The theorem concerns a comparison recurrence. It does not by itself merge two digital rivers.

## 2. Order and the phase averages

**Order up to the target.** On each progression of spacing $D$ in $[0,b^3)$ the function $F$ is nondecreasing. Indeed $F(x+D)-F(x)=(2-k)D$ where $k$ counts carries in adding $D$. Three carries would put a multiple of $b^3$ in $(x,x+D]$. Thus up to first exit we can compare a lower or upper path with the exact path from the same state, using the common residue at each clock. On the upper side we may also reduce a cost $\Delta\ge\delta$ to a congruent value in $[\delta,\delta+D)$, retaining order against the new exact path. This will be used separately on each block of $M$ clocks. All arguments below concerning limits use exact paths.

**Uniform sampling on a positive fraction of a block.** Along any sequence of bases tending to infinity take a subsequence on which $\mu_b$ converges weakly to $\mu$ on the circle. The limit is invariant under doubling. Every interval of successive phases of length between $c b$ and $C b$ with $0<c<C<\infty$ has empirical measure tending to the same $\mu$, uniformly over rotations.

To prove this, pass to further subsequences if necessary. If the period is $o(b)$, split into full periods and a negligible remainder. Otherwise we may assume the period is at least $c'b$ for fixed $c'>0$. The points in one period are distinct on the grid of denominator $D$. Hence any weak limit of the empirical measures on the indicated intervals has bounded density relative to length. It is invariant since shifting the interval changes at most two endpoints. Such a measure must be uniform. Indeed its Fourier coefficient at nonzero integer $k$ equals all its coefficients at $2^j k$. The mean of the corresponding $n$ exponential functions has squared integral $1/n$ against length by orthogonality, so integration against a bounded density tends to zero. The nonconstant Fourier coefficients vanish, which gives uniformity by trigonometric approximation. This also applies to the full cycle. The subsequence argument proves the assertion.

We will use a form of the average that is valid even with mass accumulating on both sides of zero on the circle. Put $\epsilon_i=\lfloor2\alpha_i\rfloor$. For any interval of indices,
$$
 \sum\epsilon_i=\sum\alpha_i+O(1)
$$
by telescoping $\epsilon_i=2\alpha_i-\alpha_{i+1}$. Consequently the mean of $\epsilon_i-\lfloor z+\alpha_i\rfloor$ on the intervals above tends to $1-V(z)$ at every continuity point of $V$ in UnitRotation. The integrand after telescoping is periodic as a function of $\alpha$.

## 3. First scale, a fixed number of units blocks

Take one group of $M$ clocks, writing $i=hM+qb+t$ with $0\le q,t<b$. Let $\Delta=\delta+s(h)$ be the effective cost, assumed $O(b)$ here. Write
$$
 A=\Delta+q,\qquad x=t+A+d_i+Dn .
$$
The phase congruence permits this since $hM\equiv s(h)\bmod D$ and $qb\equiv q\bmod D$. For an input below $b^3$, the exact identity
$$
 n'=n+\epsilon_i-\left\lfloor\frac{t+A-n+d_i}{b}\right\rfloor
               -\left\lfloor\frac{x}{M}\right\rfloor \tag{2}
$$
uses $t+1$ and the same $A$ at the output. It follows by using $s(x)=x-D(\lfloor x/b\rfloor+\lfloor x/M\rfloor)$. At a seam within the group the new count is $n'+1$.

Use a fixed number $N$ of complete units blocks starting at $q=q_0$. In time units of $b$ steps and height units of $M$, put
$$
 y=\frac{x}{M}-\left\lfloor \frac{x_{\rm start}}M\right\rfloor .
$$
The paths with linear interpolation have a bounded Lipschitz constant because each step before stopping is $O(b)$. Suppose
$$
 \Delta/b+q_0/b-x_{\rm start}/b^3\longrightarrow a .
$$
Every uniform limit on these $N$ blocks solves (2) of UnitRotation. For clarity, the two approximations needed in (2) above are
$$
 \frac{n}{b+1}=\frac{x}{M}+O(1/b),\qquad
 \frac nb=\frac{x}{M}+\frac{x}{b^3}+O(1/b).
$$
They hold even for $x$ of order $b^3$. Thus the last two floors together in (2) are one floor with argument
$$
 t/b+a-\{x/M\}+\alpha_i+o(1).
$$
Here the error is uniform on the fixed set of blocks. The change of $y$ over any time subinterval is the sum of these count increments divided by $b+1$, up to $O_N(1/b)$ from the seams, the two endpoint approximations and rounding. In particular the correction $x/b^3$ must be retained in the argument of the floor.

At a time inside one such unit block with limiting noninteger height, squeeze the argument on a short time neighborhood between two fixed values of $z$ plus $\alpha_i$, taking continuity points arbitrarily close to $z=\{\text{time}\}+a-\{y\}$. Apply Section 2 on that neighborhood of fixed positive length before shrinking it. At an integer height the possible limiting arguments use $z$ and $z-1$. The upper velocity bound then increases by one, precisely as in UnitRotation. Taking derivatives at differentiability points proves the claimed inclusion. This argument also proves the finite-block displacement bounds uniformly over varying starts and phases, by contradiction and compactness.

## 4. Second scale, a group of $M$ clocks

Now use time $\tau=(qb+t)/M$ and height $X=x/b^3$. Take $\Delta/b\to A_0$. The scaled paths are again uniformly Lipschitz. On every limiting nonnegative segment up to the first crossing of one, their limits satisfy
$$
 \nu_{\rm right}(A_0+\tau-X)\le \dot X\le
 \nu_{\rm left}(A_0+\tau-X) . \tag{3}
$$
Here the one-sided limits are those of the nonincreasing rotation number of UnitRotation.

Indeed, fix a differentiability point with $a=A_0+\tau-X$ and a small $\eta>0$. On a sufficiently small fixed time neighborhood the local parameter stays in $[a-\eta,a+\eta]$. Tile the corresponding integer clocks by groups of $N$ complete units blocks, discarding at most $2N$ such blocks at the two ends. By Section 3 and the separated-parameter ordering of UnitRotation, the displacements in units of $M$ on these groups are between
$$
 L_N(a+2\eta)-1-o(1),\qquad U_N(a-2\eta)+1+o(1).
$$
The extra one allows a translation of the initial height. If a bound failed, pass to a subsequence of violating groups and a convergent local parameter to obtain a contradiction. Divide by $N$ to bound the average velocities. The changes of units cancel since $M/b=b^3/M=b$. Let the base tend to infinity, then $N$ to infinity, and then shrink the neighborhood and $\eta$. This proves (3). Stopping within a group is allowed by working first on compact interior subintervals and using continuity at the endpoints.

## 5. Passage on the high-cost side is impossible

Write $\Phi,B,\Theta$ for (6)–(7) of UnitRotation at $\mu$. First suppose $A_0>\Theta$. Choose $A'<A_0$ with $B(A')<1$ and $v^+(A')<1$. This is possible by choosing a point slightly to the right of a finite integral. For a limit starting at $X(\tau_0)=0$ put
$$
 u=A'+\tau-X .
$$
Then $u(\tau_0)=A'+\tau_0$ and $u'\ge1-\nu(u)$ by (3) and strict parameter separation. In particular $u$ increases at a rate bounded away from zero. At the initial endpoint this follows also in a neighborhood just below $A'$ by the strict gap $A_0-A'$ in (3). The upper speed for $X$ stays below one. Thus the trajectory cannot reach $X=1$ by time one.

If it stays nonnegative until time one, then $u(1)\le A'+1$ and hence
$$
 1-\tau_0\le\int_{A'+\tau_0}^{A'+1}\Phi(s)\,ds
 \le(1-\tau_0)B(A') .
$$
The last inequality uses that $\Phi$ is nonincreasing. The time change follows by integrating the derivative inequality, or by the chain rule for the primitive of $\Phi$ on this bounded range. The countable discontinuity set costs no time since $u$ is strictly increasing with a lower speed bound. We have a contradiction whenever $\tau_0<1$.

For all sufficiently large bases under the upper hypothesis of Section 1, the following uniform bounds therefore hold for some $\eta>0$.

* A group starting at its left endpoint with $x\le\eta b^3$ stays below $b^3$ and cannot remain nonnegative through its entire length without a restart.
* From a fresh entry at most $200b$ anywhere within the group, the peak stays below $b^3$ and any nonnegative endpoint is at most $\eta b^3$.

For the first assertion, if no such uniform starting allowance existed, take a sequence with starting heights $o(b^3)$ violating it. In each group reduce the effective cost by multiples of $D$ into $[\delta,\delta+D)$, using the upper comparison with the exact process as in Section 2. Pass to convergent measures and scaled costs. By continuity of $\Theta$ we have $A_0\ge\Theta+\epsilon$. A first crossing or survival contradicts the preceding limit argument. For the second assertion argue the same way for that fixed $\eta$. The only possible limiting start time for survival is $\tau_0=1$, when the Lipschitz bound forces endpoint zero in scaled units. Restarting at any later small entry just applies this second assertion again. This proves part 2 by concatenation.

## 6. Positive gain on the low-cost side

Suppose $A_0<\Theta$. Any limit satisfying (3) over a nonnegative part of a group from time zero has a strictly positive gain at positive times, bounded below by $c\tau$ for some $c>0$ depending only on the limiting data. To see this choose $A'\in(A_0,\Theta)$.

If $\nu$ is at least one throughout $(A_0,\Theta)$, (3) implies $\dot X\ge1$ as long as $A_0+\tau-X<A'$, and consequently throughout by continuity. Otherwise take $A'$ with $v^+(A')<1$, slightly increasing the argument of a value below one if necessary. Put
$$
 u=A'+\tau-X+X(0).
$$
Now $u(0)=A'$ and $u'\le1-\nu(u)$ by (3). On a portion with $u>A'$ integrate from its last visit to $A'$ to see that
$$
 \int_{A'}^{u(\tau)}\Phi(s)\,ds\le \tau .
$$
Monotonicity of $u$ is not required. The primitive is Lipschitz on this range. At a time spent on a discontinuity level its composition with $u$ has derivative zero almost everywhere on that level. This follows from absolute continuity, since a differentiable function has derivative zero at any accumulation point of a level set where the derivative exists. The countably many levels therefore do not affect the inequality.

Since $B(A')>1$, $u$ cannot reach $A'+1$ by time one. The mean of $\Phi$ on a shorter initial interval is at least $B(A')$. Thus
$$
 X(\tau)-X(0)\ge \big(1-1/B(A')\big)\tau ,
$$
and the same inequality is immediate at $u\le A'$.

### Starting at zero on the large scale

A limit argument alone would allow a negative exit at time tending to zero. We exclude it on the first group. We have $A_0<\theta$. If $\mu\ne\delta_0$, choose $\max(0,A_0)<a'<\theta$. If $\mu=\delta_0$ instead, choose $\max(-1,A_0)<a'<0$. For a small fixed $\lambda>0$, all the first $\lfloor\lambda b\rfloor$ units blocks have $A\le a'b$ eventually.

While $0\le x<M$, the last floor of (2) vanishes. The update on $n$ is nondecreasing in $n$ and nonincreasing in $A$. Compare each block with incoming count zero at cost $\lceil a'b\rceil$, using the same phases. For this reference walk let $Z=t+\lceil a'b\rceil-n$. It obeys
$$
 Z'=Z+1-\epsilon_i+\left\lfloor (Z+d_i)/b\right\rfloor .
$$
The count first does not decrease and then does not increase. Indeed the scalar increment is at most one for $Z\le b/2$ and at least one for $Z>b/2$, where it stays above that dividing value. Its count minimum is therefore at an endpoint.

The final reference count is positive for large $b$, uniformly over starting phases. In the nondegenerate case, the scaled scalar $Z/b$ from $a'$ follows the increasing solution with time integral $dz/V(z)$ on this unit interval. This follows by the averaging in Sections 2–3 without any reduction modulo one of $Z/b$. The normalized paths are bounded and equicontinuous by $|Z'-Z|\le 3+|Z|/b$. Every limiting solution has derivative between $V_-$ and $V$ at the current argument. Starting at $a'>0$ it increases at speed bounded away from zero and hence the integral determines it uniquely. As $J(a')>1$, it ends strictly below $a'+1$. For $\mu=\delta_0$ the scalar stays at $a'$ in the limit, since $V=0$ in an open neighborhood of that point. This proves the count assertion in both cases. The reference need not represent an actual nonnegative position.

The actual count is consequently nonnegative before a crossing of $M$, and stays nonnegative at a seam since the count increases there by one. An entry from above $M$ has $x\ge M-O(b)$ and $n\ge b-O(1)$ by the single step bound. This count cannot decrease while below $M$ in the rest of these blocks, since $t+A-n\le a'b+O(1)<b/2$. The same applies after any later downward entry. The nonnegative count ensures a nonnegative state when $t+A\ge0$. If $t+A<0$ the actual step strictly increases the state instead. This proves nonnegativity through a fixed positive fraction of the first group unless the target is already reached.

### Finishing the ascent

Now take a sequence of attempts under the lower hypothesis. Pass to convergent measures and scaled initial costs, giving $A_0\le\Theta-\epsilon$. Unless the first group has reached the target, a first negative exit in that group would give a limit ending at zero at positive time, impossible by the positive gain. Thus the endpoint gains at least $c b^3/2$ eventually if there is no hit. Repeat for any fixed number of groups. The effective costs $\delta+s(h)$ divided by $b$ have the same limit for bounded group indices $h$. A first negative exit in a later group is excluded even at limiting time zero, since the incoming height is already a positive fraction of $b^3$. In more than $2/c$ groups a hit is compulsory. This gives a uniform $C_\epsilon$ by contradiction, since otherwise one could first take attempts missing the hit for unboundedly many groups and then the same convergent subsequence. This proves part 1.

## 7. Larger entry bounds

For part 3 adapt the induction in [CycleThreshold, Section 6](CycleThreshold.md), retaining room for negative costs. Use a pivot $P=b^a$, $a=3r-1$. For any later clock block $i=qb^j+t$ with $q\ge1$, a nonnegative excess over $P$ has upper cost $\delta+s(q)-1\ge\delta$ by digit subadditivity. The translated congruence is the required one since $P\equiv1\bmod D$. A fresh crossing from below injects at most $(a+3)b$ by the maximum of $F$ below $P$ and $\delta\ge-2b$.

If $a\le100$, take $j=2$. The first $b^2$ steps cannot reach the pivot, since $b^r+(a+3)b^3<P$ for large $b$. On later blocks apply the two bounds in Section 5 to the excess. It stays below $b^3$ and at the end is at most $\eta b^3$ if present. If $a>100$ take
$$
 v=\max(3,\lceil\log_b((a+3)b)\rceil),\qquad
 j=a-\lceil\log_b(2(a+3)b)\rceil .
$$
Then $v<r$, $j\ge6v+4$ and $b^r+(a+3)b^{1+j}<P$. For the middle inequality one may use $v\le 3+\log_{10}(a+3)$ and $\lceil\log_b(2(a+3)b)\rceil\le2+\log_{10}(2(a+3))$ for $b\ge10$, checking at $a=101$ and comparing derivatives. Strong induction on $r$ gives peak below $b^{3v}$ for the excess on each later block and return to $b^v$ at the end. Hence the total height is below $b^{3r}$ in either case.

Finally, during the last $b^{3r}$ clocks before $b^n$ with $n\ge6r+4$, the clock weight is at least $D(n-3r)$ by complementation. This exceeds $3Dr+1+2b$ for large $b$. Every continuing step decreases by at least one. Restarts are already below the required ceiling. This gives the stated return and closes the induction. $\square$

## 8. What this says about a physical row

At local drift $d=b^h-Dh-1+\delta$ the coordinate $x$ of a point $(i+1)b^h-1-x$ has exactly the update (1) as long as $0\le x<b^h$, with the negative of the physical cycle. Thus on the bounded side, from fixed-size entries or entries of size $O_b(h)$ there is no full row repetition when $h$ is sufficiently large. In fact choose $r=\max(3,\lceil\log_b(C_b(1+h))\rceil)$ in part 3 and use $3r<h$. On the growing side the bound at $b^3$ gives a full crossing for a row of that width under the starting hypothesis. It cannot be applied with $b^h$ in place of $b^3$ at arbitrary $h$.

The [finite checks](verify_cube_threshold.py) test the count equation, the scaled variables, the seam, and the monotone comparison through the third digit. The rotation numbers and the transfer as $b$ increases use the proofs, not extrapolation of the tests.
