# Coalescence for a random carry process

Fix a base $b\ge2$, $D=b-1$, $s=s_b$. The odd part of $D$ is $m$, so $D=2^\alpha m$. In [LocalMeeting](LocalMeeting.md) the process below arises as the law of the distance between two nearby digital rivers over a finite time window. This note proves its absorption estimate independently of that application.

## 1. Distribution of one increment

For an integer $g>0$, add $g$ to a sequence of independent uniform base-$b$ digits extending to the left. Let $C_g$ be the number of carries, including the carry into the next position each time a digit overflows. Set
$$
 \xi_g=s(g)-D C_g .
$$
Only finitely many carries occur almost surely. Indeed if $g$ has $l$ digits then above its top digit a continuing carry needs consecutive digits equal to $D$. Hence
$$
 \Pr(C_g\ge l+j)\le b^{-j}\quad(j\ge0).
$$
This process models a change in digit sum. For a nonnegative integer $x$, writing $C_g(x)$ for the carry count gives $s(x+g)-s(x)=s(g)-D C_g(x)$.

The probability of a carry into position $j\ge1$ is $(g\bmod b^j)/b^j$, by uniformity of the first $j$ digits. Summing and then summing the contributions of the individual digits of $g$ gives
$$
 \mathbb E C_g=s(g)/D,\qquad \mathbb E\xi_g=0 .
$$
There is a strictly positive variance bound independent of $g$. At the lowest nonzero digit of $g$, write its value as $d$. The carry there has probability $d/b$. Conditional on the carry occurring, the expected total carry count exceeds that conditional on no carry by at least 1. Couple the two additions using identical higher digits: the initial extra carry cannot suppress a later one. Therefore
$$
 \mathbb E\xi_g^2\ge D^2 d(b-d)/b^2\ge D^2(b-1)/b^2=:\nu>0. \tag{1}
$$
For each fixed integer $j\ge1$ we also have
$\mathbb E|\xi_g|^j=O_{b,j}((1+\log(1+g))^j)$. For $L$ sufficiently large and all $1\le g\le L$, the contribution from $|\xi_g|\ge L/2$ to any such fixed moment is $O_{b,j}(\exp(-c_b L))$. These follow by summing the geometric tail, using $l=O_b(1+\log L)$.

For a negative signed gap $-g$ the law of the signed digit change is $-\xi_g$. This follows by translation of uniform digits. More explicitly, subtracting $g$ modulo $b^h$ leaves a uniform residue, and the chance of a carry or borrow beyond the first $h$ digits goes to zero for fixed $g$.

## 2. The distance process

From a current distance $g>0$ take a fresh independent digit sequence and set
$$
 G'=|g+\xi_g|.
$$
Zero is absorbing. This is the absolute value of a signed process $Z$ whose next increment from $Z\ne0$ has distribution $\operatorname{sgn}(Z)\xi_{|Z|}$. Hence
$$
 Z'\equiv2Z\pmod D .
$$
If $m\nmid Z_0$, zero is impossible. If $m\mid Z_0$, after at most $\alpha$ steps all distances are multiples of $D$.

**Theorem.** For the process starting at $G_0=g$ with $m\mid g$,
$$
 \Pr_g(G_n\ne0)\le C_b\frac{1+g}{\sqrt{n+1}} . \tag{2}
$$
In particular absorption occurs almost surely.

### A function controlling excursions

First suppose $g$ is a positive multiple of $D$. At every such state there is a positive chance of absorption in the next step. Indeed $J=(g+s(g))/D$ is integral and $J\ge l$, where $l$ is the digit length of $g$: use $g\ge b^{l-1}$ and $b^{l-1}\ge (b-1)(l-1)$. Beginning at the lowest nonzero digit of $g$, prescribe $J$ consecutive digits equal to $D$, then one zero. This gives exactly $J$ carries and $g+\xi_g=0$.

Consider $f(x)=x+\log(1+x)$ for nonnegative $x$. We have
$$
 \mathbb E f(|g+\xi_g|)\le f(g)
$$
for all sufficiently large $g$. On $|\xi_g|\le g/2$, Taylor's inequality gives
$$
 f(g+\xi_g)\le f(g)+f'(g)\xi_g
       -\frac{\xi_g^2}{2(1+3g/2)^2}.
$$
Outside this event the error relative to the linear approximation is at most $4|\xi_g|$, since $f$ is 2-Lipschitz and $\big||g+\xi_g|-g\big|\le|\xi_g|$. The mean increment of the signed variable is zero, the removed tail moments are exponentially small, and (1) bounds the quadratic contribution away from zero before division by $2(1+3g/2)^2$.

For a sufficiently large constant $A_b$ the function
$$
 V(g)=f(g)+A_b\mathbf1_{g>0}
$$
therefore has nonpositive mean increment on the whole set of multiples of $D$. There are only finitely many smaller positive states to treat, and the added term has strictly negative mean increment at each by the one-step absorption event. We have $g\le V(g)\le 2g+A_b$.

### Time until absorption or escape

Let $L=\lceil\sqrt n\rceil$ and stop at the first distance 0 or at least $L$, or at time $n$, whichever comes first. Write $\sigma$ for this bounded stopping time. It suffices to consider $0<g<L$ and large $n$. By summing the conditional increments before $\sigma$ we obtain
$$
 \mathbb E G_\sigma\le \mathbb E V(G_\sigma)\le V(g),\qquad
 \mathbb E G_\sigma^2\ge g^2+\nu\mathbb E\sigma .
$$
The second estimate follows from $(G')^2=(g+\xi_g)^2$ at each positive input. The probability of reaching $L$ or higher is at most $V(g)/L$. Also
$$
 \mathbb E G_\sigma^2\le 2L V(g)+O_b(n\exp(-c_b L)).
$$
Indeed up to $2L$ use $G_\sigma^2\le2L G_\sigma$. A larger value must arise in one of the first $n$ steps from a state below $L$ with $|\xi|\ge L$. There $(G')^2\le4\xi^2$, so the second tail moment bound applies.

Consequently the probability of survival to $n$ is bounded by the probability of reaching $L$ plus $\Pr(\sigma=n)$, hence by
$$
 V(g)/L+2LV(g)/(\nu n)+O_b(\exp(-c_b L)).
$$
This gives (2) for multiples of $D$. It also bounds the probability of reaching $L$ at any time up to $n$ by $O_b((1+g)/L)$.

For $m\mid g$ the first $\alpha$ steps have $\mathbb E G_j=O_b(1+g)$ for $0\le j\le\alpha$ by the first moment estimate. Condition at that time and use the result on multiples of $D$, enlarging the constant to include bounded $n$. The same argument and Markov's inequality over these first steps give
$$
 \Pr_g\left(\max_{0\le j\le n}G_j\ge\lceil\sqrt n\rceil\right)
 \le C_b(1+g)/\sqrt n . \tag{3}
$$
This completes the proof. $\square$

The fresh digits at every step are part of the definition of this process. They are not an independence assumption about a deterministic river. The finite-window comparison with actual iterates uses [LowDigits](LowDigits.md).
