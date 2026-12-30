# Multiplicative growth of an inverse-time integral

**Status.** Hand proof. A single estimate gives the first passage count for the original phase field and for a first velocity. The constant in the logarithm depends only on the decrease of the field over one unit of its argument. The [integer calculation](verify_return_growth.py) applies the estimate through three more digit levels.

## 1. A passage in at most logarithmically many periods

Let $f$ be a nonincreasing right-continuous field as in [RotationIteration](RotationIteration.md), positive below $p_0$, zero on $(p_0,q_0)$ and negative above $q_0$, with $q_0-p_0\le1$. Write $p$ for the left endpoint of the zero-speed interval of $Rf$. Thus $q_0-1\le p\le p_0$ and, with the usual infinite value at $f\ge1$,
$$
       \phi(z)=\frac1{1-f(z)},\qquad \int_p^{1+p}\phi\le1.
$$
Suppose that for some $\delta>0$,
$$
                 f(z)-f(z+1)\ge\delta\quad\text{a.e.}               \tag{1}
$$
The hypothesis $f(z)-f_-(z+1+\theta)\ge\delta$ for all $\theta>0$ implies (1).

In the periodic comparison from an integer at time zero require only the lower inequality
$$
             Y'\ge f(a+\{t\}-\{Y\})\quad\text{a.e.},\qquad a\le p-r
$$
with $r>0$. A reached integer cannot be lost, by the positive-speed argument of RotationIteration, Section 2. The following estimate applies also from a higher start below the target.

**Proposition.** The next integer has been reached by period $n$ whenever
$$
                  \boxed{\quad (1+\delta)^{n-1}>1+1/r .\quad}      \tag{2}
$$
In particular each unsuccessful period at the original phase field doubles a lower bound on a single integral.

**Proof.** Subtract the starting integer and suppose there has been no hit through $n$. Decrease $r$ a little to $\rho>0$, retaining (2) at $\rho$. Set
$$
 u_i=\rho+Y(i),\qquad
 I(u)=\int_{p-u}^{p}\phi,\qquad J(u)=\int_{1+p-u}^{1+p}\phi .
$$
Then $\rho\le u_i<1+\rho$. At the beginning of any of the $n$ periods, $f_-(p-u_i)<1$. Indeed if the left limit is at least one, the strict difference $p-\rho-a>0$ lets the height advance at speed at least one. To see this, as long as the gain since the beginning of the period is at least the elapsed time minus half this difference, the argument stays strictly below $p-u_i$. Integrating preserves that inequality until the hit.

Consequently $\phi$ is bounded on $[p-u_i,\infty)$ and $\int_p^{1+p}\phi=1$ by continuity of the one-period integral at $p$. In that period put $Z(v)=p-\rho+v-Y(i+v)$ for $0\le v\le1$, including the right endpoint by continuity. Then $Z'\le1-f(Z)$. We have $Z(0)=p-u_i$ and $Z(1)=p+1-u_{i+1}>Z(0)$. Integrating the primitive of $\phi$ after the last visit to $Z(0)$ gives
$$
                 \int_{p-u_i}^{1+p-u_{i+1}}\phi\le1 .
$$
The primitive is Lipschitz here, and its composition has derivative zero almost everywhere on each of the countably many discontinuity levels of $\phi$. Subtract the identity on $[p,1+p]$ to obtain
$$
                        J(u_{i+1})\ge I(u_i).                       \tag{3}
$$

On $[p-u_i,p)$ we have $0\le f<1$. Thus
$$
     \frac{\phi(z)}{\phi(z+1)}
            =1+\frac{f(z)-f(z+1)}{1-f(z)}\ge1+\delta
$$
almost everywhere there. It follows that $I(u_i)\ge(1+\delta)J(u_i)$. Starting with (3) in the first period and iterating through the remaining ones gives
$$
    1+I(\rho)=J(1+\rho)>J(u_n)
                   \ge(1+\delta)^{n-1}I(\rho).
$$
But $I(\rho)\ge\rho$, contradicting (2). $\square$

The comparison uses the two integrals over intervals exactly one unit apart. It remains valid when $u_i>1$ and does not require a bound on the derivative of the field.

## 2. Integer counts at the higher levels

Use [DigitProfile, Section 3](DigitProfile.md). At level one take $\delta=1/k$, where $k=1$ for the original phase field, or for instance $k=4$ for the matched field of [ReturnMoments](ReturnMoments.md). Fix $B=2^e\le b<2B$. Measure **both** the price reduction and the height already earned in units of $1/b$. Use test reductions $s=1,2,4,\ldots,B$.

At the first level the number $N_1(s)$ of periods sufficient at reduction $s/b$ is bounded by the least $n\ge1$ with
$$
                    (k+1)^{n-1}s\ge k^{n-1}(2B+s).                \tag{4}
$$
The strict inequality in (2) follows from $b<2B$.

For the next level and a proposed reduction $s/b$, begin with $m=0$. In each period increase $m$ by
$$
        \max_u\left\lfloor
              \frac{\min(B-1,s+m-u-1)}{N_j(u)}
                    \right\rfloor ,                               \tag{5}
$$
using the available reductions at the preceding level. Discard this trial if the increment is nonpositive. Reaching $2B$ after $n$ periods gives $N_{j+1}(s)=n$ as an upper bound. Indeed before the hit the fractional height in units of $1/b$, rounded down, is at least $m$. For a positive increment $q$ in (5) we have
$$
               qN_j(u)<b,\qquad qN_j(u)+u<s+m .
$$
These are precisely the two strict inequalities in (6) of DigitProfile. The comparison there protects the newly acquired integer height for the rest of the period. A height of $2B/b$ is impossible without a hit.

For a return or launch needing $l=1$ or $2$ such hits use
$$
                  R=\min_s(s+lN_j(s)+4).
$$
The reduction $R/b$ leaves more than $2/(b-1)$ after the required waiting time and the price $s/b$ for $b\ge3$. Check separately that $lN_j(s)$ fits the permitted time. The construction of the returns, the reverse estimates and the transfer to integer motion retain their own hypotheses in DigitProfile and [ProfileEntrance](../rivers/ProfileEntrance.md).

For example at $2^{21}\le b<2^{22}$ the direct four-digit calculation uses numerators $29,235,1357$ for the three returns, with the last one also sufficient for the launch. Starting with a velocity of drop $1/4$, the next two returns and the two-hit launch use $72,556,980$. These are outputs of (4)–(5), with 22 possible input radii per level. No phase, denominator or radix is enumerated.

Run `python -B verify_return_growth.py` in this directory. The program gives the same counts with the appropriate $e$ for each of the nine dyadic intervals from $2^{18}$ to $2^{27}$.
