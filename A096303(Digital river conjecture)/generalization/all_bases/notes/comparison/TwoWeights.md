# Two digit weights at a supported slope

**Status.** Hand proof candidate. Let $b\ge2$ be fixed, $D=b-1$. Use the line set $\mathcal L$ of [BernoulliLines](BernoulliLines.md), with any one of the rules and phase conventions there. We say $(c,v)\in\mathcal L$ has **strict support** if it minimizes $a-wp$ over $(a,w)\in\mathcal L$ for each $p$ in a nonempty open subinterval of $(0,\infty)$. Equivalently it suffices to have two distinct supporting parameters. Put $U=b^v$.

## 1. An obstruction to recovery

Use the fixed coefficient $c$. For any record limit $f$ take $y(t)=f(t)/U$. There are two distinct positive numbers $\lambda_1<\lambda_2$ such that both functions
$$
                   V_{\lambda_i}(t)-V_{\lambda_i}(y(t))             \tag{1}
$$
are nondecreasing. In fact with $L_\lambda=\sum_{d=0}^D e^{-\lambda d}$ we take any two weights for which $p=\log L_\lambda/\lambda$ is a supporting parameter. The claim follows from (4) of BernoulliLines and $V_\lambda(Ux)=L_\lambda^v V_\lambda(x)$.

**Theorem.** There are constants $C>0$ and $\kappa>1$ such that for every such limit on $[1,b]$ and every $0<\theta<1/2$,
$$
 \begin{array}{ll}
 y(1)\le1-\theta &\Longrightarrow\
                 y(b)\le b-C^{-1}\theta^{1/\kappa},\\
 y(1)\le1+\theta &\Longrightarrow\
                 y(b)\le b+C\theta^{\kappa}.
 \end{array}                                                        \tag{2}
$$
The constants are uniform at the fixed base and given comparison. In the second line one can replace the hypothesis by $y(0)\le\theta$ and the conclusion by $y(1)\le1+C\theta^\kappa$ on $[0,1]$. Here we use normalized errors, so a deficit at time one forces an error **much larger than that deficit** at the next power when the first deficit is small.

For the original integer comparison this has two consequences, with all constants allowed to depend on the fixed data.

* There are $\delta,\eta>0$ and $T_0$ such that from all entries $t_0\ge T_0$ with $x(t_0)\le\delta U t_0$, at every power $S\ge t_0$ the peak through $S$ is at most
$$
                            (1-\eta)U S .                           \tag{3}
$$
  The peak includes all available values if the path stops before $S$.
* There is a $\theta_0>0$ such that on $[0,S]$, for all sufficiently large powers $S$, the peak from any entry of height at most $\theta_0 U S$ is at most $(1+\theta_0/2)US$.

No bounded-peak assumption at coefficient $c-1$ is used. Such an assumption can fail when the supported slope is faster than the first slope.

## 2. Three local exponents of the same measure

Write
$$
          d_\lambda(z)=\frac{\log L_\lambda+\lambda z}{\log b}
                   \qquad(0\le z\le D).
$$
At an integer $j\ge1$ the mass immediately to the left, on length $u$, is comparable to $u^{d_\lambda(D)}$ as $u\downarrow0$. To its right the mass is comparable to $u^{d_\lambda(0)}$, also valid at zero. This follows first for lengths $b^{-k}$ from (2) of BernoulliLines, then by containment. The constants can depend on $j,b,\lambda$.

At $t_*=1+1/(b+1)$, on either side the mass on length $u$ is comparable to $u^{d_\lambda(D/2)}$. The fractional digits alternate $0,D$, so the sum of their first $k$ terms is $kD/2+O_b(1)$, and the point's distance from either boundary of its order-$k$ interval is at least $b^{-k}/(b+1)$. For an upper bound use the whole interval at a scale just large enough to contain the chosen side. For a lower bound use an aligned subinterval of length comparable with $u$ **inside** that side, at an order only $O_b(1)$ greater. This argument works also at $1/(b+1)$.

Put
$$
     p_i=\frac{\log L_{\lambda_i}}{\lambda_i},\qquad
     R_i(z)=\frac{d_{\lambda_i}(z)}{d_{\lambda_i}(D/2)}
           =\frac{p_i+z}{p_i+D/2}.
$$
Since $p_1>p_2$, we have
$$
                       R_1(D)<R_2(D),\qquad R_1(0)>R_2(0).         \tag{4}
$$

## 3. Proof of the two powers in (2)

In the first case let $d=b-y(b)$ and $g=t_*-y(t_*)$. Both are positive by (1). When $d$ is small the intermediate gap is small too, by (1) and strict increase of $V_{\lambda_1}$. At either weight the left endpoint forces
$$
                     g\gg\theta^{R_i(D)}
$$
and the right endpoint forces $g\ll d^{R_i(D)}$. These are just the three masses in (1), estimated by Section 2. Use the first inequality at $i=1$ and the second at $i=2$. Thus
$$
                    d\gg\theta^{R_1(D)/R_2(D)} .
$$
If $d$ is bounded below by a fixed positive constant the conclusion holds by reducing its implied constant.

In the second case we need only consider $d=y(b)-b>0$. Then $g=y(t_*)-t_*>0$ as well. By (1) the right masses are nonincreasing, so $g\ll\theta^{R_i(0)}$ and $g\gg d^{R_i(0)}$. This time take $i=1$ in the upper bound and $i=2$ in the lower one, to get
$$
                     d\ll \theta^{R_1(0)/R_2(0)} .
$$
The estimates are needed only for small $\theta$, when both gaps are small by (1). All larger $\theta$ in the stated range are covered by (1) with a larger constant. The same proof on $[0,1]$ uses the intermediate point $1/(b+1)$.

Take $\kappa=\min(R_2(D)/R_1(D),R_1(0)/R_2(0))>1$ by (4). This proves (2).

## 4. From the limits back to individual powers

First choose $\delta<1/b$. Given a late entry, the first power $S\ge t_0$ has $t_0/S>1/b$. Upon scaling by $S$ the normalized initial height is at most $\delta$, and the record is constant before $1/b$. Thus any limit satisfies
$$
     V_{\lambda_1}(y(1))\le V_{\lambda_1}(\delta)
                +1-V_{\lambda_1}(1/b)<1 .
$$
This holds uniformly over the original finite paths up to an error tending to zero, by subsequence compactness. Choose $\eta>0$ small enough for an upper bound $1-2\eta$ on the limiting heights here, and so small that $C^{-1}\eta^{1/\kappa}>2b\eta$.

At any power $S$ with $x(S)\le (1-\eta)US$, consider just the part starting at $S$, taking the running maximum from that point. Scaling by $S$ and applying the first line of (2) bounds its peak through $bS$ by $(1-\eta)UbS$ for all sufficiently large $S$. Otherwise a sequence of failures has a record limit on $[1,b]$ violating the strictly stronger limiting estimate. These arguments allow a stopped path by constant extension. All earlier values are covered by the previous peak estimate. Induction proves (3). The final assertion of Section 1 follows by choosing $C\theta_0^\kappa<\theta_0/2$ on $[0,1]$ and using compactness again. $\square$

In particular, a single path with $x(t)/t\to U$ cannot have $x(S)\le (1-\eta)US$ at any sufficiently large power, since this would restore the same gap at every following power. Here $\eta$ may be made arbitrarily small with a corresponding increase of the lower cutoff on $S$.

The application to powers at speed $b$ is in [FastLines](FastLines.md). The [checks](verify_fast_lines.py) include the digit masses at the three points, the ordering (4) and the linear bounds on the support parameters.
