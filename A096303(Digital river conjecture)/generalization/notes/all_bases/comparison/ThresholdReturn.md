# A return after the first high digit

This note continues [CycleThreshold.md](CycleThreshold.md). It distinguishes two phenomena. The first crossing of $b^2$ can occur quickly even when trajectories from every bounded entry set stay bounded over the whole infinite clock.

Fix a nonzero cycle of length $l$ as in that note. Take $b\to\infty$ through the allowed radices, put $D=b-1$, $M=b^2$, and use its parameters $p,V,J,\theta$. Set
$$
 u=V(\theta-),\qquad \Lambda=1+1/u,\qquad
 R(b)=\log_\Lambda(b/\log b)
$$
with natural logarithm inside the parentheses. We have $0<u<1$ since $V$ is nondecreasing and $J(\theta)=1$. In particular $\Lambda>2$. For the two-residue cycle $u=1/2$ and $\Lambda=3$.

**Theorem.** There is a constant $C_0$ depending only on the cycle such that in all sufficiently large allowed radices, for every integer
$$
 \delta\ge\theta b-R(b)+C_0,
$$
the upper comparison
$$
 x_{i+1}\le F(x_i)+1-\delta-s_b(i),\qquad
 x_i-i-\delta\equiv d_i\pmod D \tag{1}
$$
has the following bounds for any starting phase.

* With arbitrary nonnegative entries or restarts at most $100D$ the peak is below $2M$. At the end of every block of $M$ clocks the value is at most $100D$, if present.
* For entries at most $b^r$ with $r\ge2$, the peak is at most $b^{3r}$, with return to $b^r$ at every $b^n$, $n\ge6r+1$.

In particular for every fixed displacement $h$, the critical costs $\lfloor\theta b\rfloor+h$ are eventually on this bounded side. The same holds in a growing interval **below** the two-digit threshold. For example, take $\delta=\lfloor\theta b-\tfrac12 R(b)\rfloor$. By the growth theorem of the threshold note the exact canonical paths $x_0=\delta+d_0$ reach $M$ before clock $M$. Every such path is nevertheless below $2M$ for as long as it remains nonnegative.

## 1. Scalar transfer near the transition

Use the scalar variable and the equality walk
$$
 Z\longmapsto Z+1-\epsilon_i+\lfloor(Z+d_i)/b\rfloor
$$
of the threshold note. Let $T(z)$ be its value after $b$ consecutive updates starting from $z$, in any phase. There exist $\rho>0$ and $K<\infty$ depending only on the cycle such that
$$
 T(z)-b=\theta b-\Lambda(\theta b-z)+O(1)
 \qquad(\theta b-\rho b\le z\le\theta b). \tag{2}
$$
The absolute error is at most $K$ uniformly. Indeed, for small positive $a$ the function $V$ is constant and equal to $u$ on $(\theta-a,\theta)$, and equal to $u+1$ just to the left of $\theta+1$. Choose $\rho$ small enough to fit both intervals, allowing the latter interval to be $\Lambda$ times as long. With $e=\theta b-z$, the integral of $1/V$ from $z/b$ to $\theta+1-\Lambda e/b$ equals
$$
 1+\frac{e}{bu}-\frac{\Lambda e}{b(u+1)}=1.
$$
Round the upper endpoint times $b$ to an integer. The passage-time bound (4) of the threshold note puts its first crossing within a constant number of steps of $b$. The walk has bounded increments near this crossing, proving (2). This proof also covers a breakpoint at $\theta$ itself.

In the original inequality (1), put $i=qb+t$, $0\le t<b$, and
$$
 A_q=\delta+s_b(q),\qquad
 x=t+A_q+d_i+Dn,\qquad Z=t+A_q-n .
$$
For a nonnegative uninterrupted portion the actual $Z$ dominates the scalar walk at every step. Consequently if $z$ is the incoming $Z$ and $z'$ the next block's starting value across an ordinary seam, the deficit $e=(\theta b-z)_+$ satisfies
$$
 (\theta b-z')_+\le\Lambda e+K' \quad(e\le\rho b). \tag{3}
$$
Here $K'$ is constant. For $z\ge\theta b$ use monotonicity and round the starting point down.

## 2. The part that can grow

In a block of length $M$ subtract its clock prefix. This increases $\delta$ by the prefix digit sum and rotates the cycle. We may therefore take $q=0,\ldots,D$, $A_q=\delta+q$. Write $C=2000l^4$. If $\delta\ge\theta b+C$ then the first threshold result already applies. Otherwise separate the initial consecutive blocks of length $b$ with
$$
 A_q<\theta b+C+1 .
$$
Their number is at most $R(b)+C+2-C_0$. They are followed by the other blocks through $q=D$.

In the initial part each fresh start at $t_0$ with $x\le100D$ has $Z\ge\theta b+t_0-O(\log b)$. Even if this block is incomplete, its ending $Z$ is at least $(\theta+1)b-O(\log b)$. To see this, the integral of $1/V$ on $[\theta+t_0/b,\theta+1]$ is at most $1-t_0/b$ because $1/V$ is nonincreasing and its mean on $[\theta,\theta+1]$ is 1. Moving the initial point back by $O(\log b)$ scalar units costs at most $O(\log b)$ further steps by (4) of the threshold note. Bounded increments at the target give the asserted endpoint estimate.

After an ordinary seam this is a deficit at most $K_1\log b$. Allow the same bound at a fresh block start at $t_0=0$. Here $K_1$ can be chosen independently of $C_0\ge0$, since the lower bound $\theta b-R(b)$ suffices for these estimates. Iterating (3), every deficit in this initial string is at most
$$
 K_2\log b\ \Lambda^{R(b)+C+2-C_0}
   = K_2\Lambda^{C+2-C_0} b .
$$
Choose $C_0$ so large that the last coefficient is below $\min(\rho/2,1/(4l))$. This closes the estimate by first crossing and allows arbitrary restarts.

Hence the incoming $n$ in each full initial block is at most $b/(4l)+O(\log b)$. On a partial first block from a restart it is at most 100. Since $Z$ is positive and increases by at least one per full period, $n$ increases over the block by at most $b-b/l+1$ at any time. It follows that $x<M$ throughout the initial string for large $b$.

## 3. An upper ceiling and the final drop

In every remaining block $A_q\ge\theta b+C+1$. Subtract $M$ from the state on nonnegative excursions above this pivot. The excess has effective cost $A_q-1$ and the correct phase, since $M\equiv1\bmod D$. A crossing from below has size at most $2D$. Part 2 of the threshold theorem gives an excess strictly below $M$ and an endpoint excess at most $100D$. These conclusions also apply after an initial block in which the only entries are fresh starts below the pivot. It follows that $x<2M$ throughout and that every subsequent block starts at most at $M+100D$.

We now need the stronger return to $100D$. Use a fixed number of the last blocks, to be chosen independently of $b$. In those blocks
$$
 A_q=(1+\theta)b+O(\log b).
$$
In particular a nonnegative excess $v=x-M\le100D$ never increases since its update is at most $F(v)+2-A_q-t$ and $s_b(v)\le D+100$. A crossing from below still injects at most $2D$. Thus throughout these last blocks we have $x\le M+100D$, so $n\le b+102$.

In the first of these terminal blocks consider its last $\lfloor\theta b/4\rfloor$ inputs. We have
$$
 Z=t+A_q-n\ge(1+\theta/2)b .
$$
The increment of $Z$ is therefore at least $2-\epsilon_i$. Relative to unit advance of $t$, the count $n$ falls by at least 1 in each full period of $l$ steps. Thus either a fresh start has already supplied the return at that block end, or $n_{\rm end}\le b-\kappa b$ with, for example, $\kappa=\theta/(8l)$ for large $b$. Any new start within these blocks has its required endpoint bound by part 2 of the threshold theorem applied to $x$ itself.

At the next block start we now have $Z\ge(\theta+\kappa/2)b$. Since $J(\theta+\kappa/2)<1$, there is a fixed $\gamma>0$ with
$$
 T(z)\ge z+b+\gamma b\qquad(z\ge(\theta+\kappa/2)b).
$$
Indeed it suffices to check the least such integer $z$ by monotonicity of $T(z)-z$. Enlarge the integral endpoint by $2\gamma$ in scaled units, keeping the integral below 1, and apply the passage-time estimate. By (3) of the threshold note the seam in this terminal string subtracts exactly $b$ from $Z$. Thus each further block decreases $n$ from start to next start by at least $\gamma b-1$.

Taking $2+\lceil3/\gamma\rceil$ terminal blocks suffices. If there were no fresh start or negative exit and no return to $100D$, the final $n$ would be below $-b$, incompatible with a nonnegative $x$. This proves the block return. On the last block only the output in the old coordinates is needed, so the next prefix carry causes no exception.

## 4. Increasing the floor

Use Section 6 of [the threshold note](CycleThreshold.md) with the initial block length $b^2$ instead of $b$. For clarity, take $a=3r-1$, pivot $b^a$. For $a\le100$ the first $b^2$ steps do not reach it since $b^r+Da b^2<b^a$. In each later block of length $b^2$ the excess has effective cost at least $\delta$, and every entry is at most $Da\le100D$. Sections 2 and 3 give a peak below $2M$ and return to $100D$. For $a>100$ the strong induction on $r$ from the threshold note applies unchanged, using the smaller power floor there. The last $b^{3r}$ steps before any $b^n$, $n\ge6r+1$, give return by strict decrease between entries. This proves both assertions. $\square$

## 5. Location of the first crossing on the other side

For an exact path starting at $x_0=\delta+d_0$ put $e_0=\theta b-\delta$. Suppose $e_0\to\infty$ and $e_0=o(b)$. Its first arrival at or above $M$ occurs in units block
$$
 \log_\Lambda(b/e_0)+O(1),
$$
where the block number starts at zero. This describes the time of first passage and makes no assertion of continued growth.

Indeed before that passage all the scalar updates are equalities. The proof of part 1 of the threshold theorem ensures nonnegativity of the exact path. While $e_q=\theta b-z_q\le\rho b$, (2) gives $e_{q+1}=\Lambda e_q+O(1)$. Thus $e_q$ lies between $\Lambda^q(e_0-K'')$ and $\Lambda^q(e_0+K'')$ for a fixed constant $K''$. As long as $e_q\le\min(\rho/2,1/(4l))b$, the same peak argument as in Section 2 excludes a crossing. Once this level is exceeded, each still nonnegative $z_q$ has a decrement of at least a fixed positive multiple of $b$ by (5) of the threshold note. Negative $z_q$ have the same property by comparison with 0. Only boundedly many blocks can remain before exit.

In particular if $e_0=R(b)+O(1)$ then the first crossing occurs at block $R(b)+O(1)$, the same scale as the end of the initial string in Section 2. This explains the logarithmic correction in the sufficient boundedness result.
