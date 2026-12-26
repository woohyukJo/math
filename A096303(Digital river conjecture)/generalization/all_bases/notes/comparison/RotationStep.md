# The limiting velocity is a step function

Take a doubling-invariant probability measure $\mu$ on the circle. With the conventions of [RotationIteration](RotationIteration.md) put
$$
 f_0(s)=\int(\alpha-\lfloor s+\alpha\rfloor)\,d\mu(\alpha),
       \qquad f_{j+1}=R f_j .
$$
For a nonincreasing right-continuous $f$ the rotation operation uses the long-time speeds of
$$
 z=a+\{t\}-\{y\},\qquad
      f(z)\le\dot y\le f_-(z-\mathbf1_{\mathbb Z}(y))              \tag{1}
$$
and takes the right-continuous representative. The subscript $-$ means a left limit. We take locally absolutely continuous solutions and impose the bounds almost everywhere. Set $U=\sup_s\int\{s+\alpha\}\,d\mu(\alpha)$.

**Theorem.** There is a number $\Xi=\Xi(\mu)$ in $[1-U,1/2]$ such that, locally uniformly away from the indicated boundary,
$$
           \boxed{\qquad
               f_j(s)\longrightarrow
                 \begin{cases}
                         1,&s<-\Xi,\\
                         0,&s>-\Xi .
                  \end{cases}
                         \qquad}                                    \tag{2}
$$
For every $\lambda>0$ the following exact limits hold:
$$
 \begin{split}
       K_j^+(\lambda)&=\sup_s(f_j(s))_+ e^{\lambda s}
                              \ \downarrow\ e^{-\lambda\Xi},\\
       K_j^-(\lambda)&=\sup_s(-f_j(s))_+ e^{-\lambda s}
                              \ \downarrow\ 0 .
 \end{split}                                                        \tag{3}
$$
For a finite nonzero cycle let $l$ be the largest fraction below $1/2$ on the cycle. Then $\Xi\le l$. If $l>1-U$ the lower inequality is strict, $\Xi>1-U$.

This describes the size of the velocities, including the entire range where their limit is zero. The earlier threshold $\Lambda$ in RotationIteration describes the limiting **sign intervals** of the individual $f_j$. In particular a positive $f_j(s)$ for every finite $j$ need not have positive limit. The theorem makes no claim at $s=-\Xi$.

## 1. Weights and compact sets of possible maximizers

We use the existence, ordering and compactness in RotationIteration, Section 1. For fixed parameter $a$, the maximum displacement divided by $n$ over $n$ whole periods tends to $v^+(a)$, its infimum over $n\ge1$. The minimum converges to $v^-(a)$, its supremum. We will use
$$
                v^-(a)\le (Rf)(a)\le(Rf)_-(a)\le v^+(a).          \tag{4}
$$
The first inequality follows by taking a decreasing parameter limit and using lower semicontinuity of each finite-period minimum. For the last use upper semicontinuity of every finite-period maximum. Both follow from compactness after reducing the starting value modulo one.

Both weights in (3) are nonincreasing by [GeometricThreshold, Section 1](GeometricThreshold.md). For clarity, a derivative is zero almost everywhere on every integer level set of a path. Thus an exponential upper bound gives, almost everywhere,
$$
           e^{-\lambda\{y\}}\dot y
             \le K_j^+ e^{-\lambda a}e^{-\lambda\{t\}} .
$$
The lower bound has the opposite sign in the exponents and right side $-K_j^-e^{\lambda a}e^{\lambda\{t\}}$. Each side has a primitive equal to its period average times the unwrapped coordinate plus a bounded error. Integrating proves the assertions for the limiting speeds and hence for $R$. The same note gives
$$
           -(s-L)_+\le f_j(s)\le (U-s)_+,\qquad
                       L=\inf_s\int\{s+\alpha\}\,d\mu(\alpha).       \tag{5}
$$
These bounds hold for the left limits too. Consequently if the limit of either weight is positive, almost-maximizing parameters stay in a common compact interval. This includes parameters maximizing the positive weight with the left limit in place of the value. The supremum is unchanged by that choice.

We have $f_0(-1/2)=1$ for the nonzero part of the measure and for the atom at zero. Indeed doubling invariance gives $\int\alpha\,d\mu=\mu([1/2,1))$ and $\mu(\{1/2\})=0$. The line $y=t$ is then a solution of (1). More generally if $f(s)\le1\le f_-(s)$, the line at parameter $s$ gives $(Rf)(s)\le1\le(Rf)_-(s)$ by ordering at separated parameters. Thus the positive weight is at least $e^{-\lambda/2}$ throughout. For a finite cycle we can also use $s=-l$ because $f_0(-l)\le1\le f_{0,-}(-l)$.

## 2. A necessary equality on one unit of time

Fix either weight with a positive limit $K$. Use $\sigma=+1$ for the positive weight and $-1$ for the negative weight. Let $\mathcal A$ consist of all limits $a$ along $j\to\infty$ of parameters $a_j$ for which
$$
                 \sigma f_j(a_j)e^{\sigma\lambda a_j}\to K .
$$
Allow use of a left limit as well. This is a nonempty compact set by (5) and diagonal selection. Write
$$
          V=\sigma K e^{-\sigma\lambda a},\qquad
          W(x)=\frac{\int_0^x e^{-\sigma\lambda\{s\}}ds}
                        {\int_0^1 e^{-\sigma\lambda s}ds}.
$$
The strictly increasing map $W$ commutes with translation by one, fixes all integers and is bi-Lipschitz.

**Claim.** For each $a\in\mathcal A$ there is a path $y$ on $[0,1]$ with
$$
                        W(y(t))=W(y(0))+V W(t)                     \tag{6}
$$
such that, at every $0<t<1$ with $y(t)$ nonintegral,
$$
                             a+t-\{y(t)\}\in\mathcal A .             \tag{7}
$$

To prove this take the preceding functions $f_{j-1}$ on a realizing subsequence. By (4) and the exponential bound, the extremal speeds in the chosen direction at $a_j$ tend to $V$. Choose paths on arbitrarily many periods attaining mean displacements tending to $V$. The nonnegative defects
$$
                    K_{j-1}^{\sigma} e^{-\sigma\lambda a_j} W'(t)
                           -\sigma W'(y_j)\dot y_j
$$
have mean tending to zero, since $W(x)-x$ is bounded. Here $K_i^\sigma$ denotes the corresponding one of (3). The product involving $W'$ at an integer level can be assigned zero there, as in Section 1. At least one whole period has defect integral tending to zero. Translate that period and the starting height by integers to start at time zero in $[0,1]$ in height. The defect bound on every subinterval of this period and convergence of the starting values on a subsequence imply uniform convergence to (6).

Now fix $t$ as in (7). Take nonexceptional times $t_j\to t$ at which the defects tend to zero, possible by the integral bound and nonnegativity. Outside the integer levels the upper derivative in (1) is bounded by $f_{j-1,-}(z_j)$, and the lower by $f_{j-1}(z_j)$ in the opposite direction. With $z_j=a_j+t_j-\{y_j(t_j)\}$ the vanishing defects force
$$
  \begin{cases}
     f_{j-1,-}(z_j)e^{\lambda z_j}\to K,&\sigma=+1,\\
     -f_{j-1}(z_j)e^{-\lambda z_j}\to K,&\sigma=-1 .
  \end{cases}
$$
Thus the limiting argument belongs to the same set of possible maximizers, proving (7). $\square$

## 3. The two extremes

For $\sigma=-1$, choose the largest $a\in\mathcal A$. In (6) the slope $V$ in $W$ coordinates is strictly negative. As $t$ approaches one from below, $y(t)$ decreases to $y(1)$, so $\{y(t)\}$ tends either to a value below one or to zero at an integer. Hence $\{y(t)\}<t$ for some nonintegral height in the interior. This contradicts (7) by producing a larger parameter. Thus $K_j^-\to0$.

For $\sigma=+1$, choose the smallest $a\in\mathcal A$. If $V>1$, the line $W(y(0))+V T$ for $0<T<1$ crosses an integer in the interior. Immediately before that crossing $\{y(t)\}>t$. This violates minimality by (7). Thus the maximum possible $V$ on $\mathcal A$ is at most one.

At the largest $a$, if $0<V<1$ the affine line in (6) either crosses an integer in the interior or does not. Immediately after an interior crossing one has $\{y(t)\}<t$. If it does not cross and its endpoint is nonintegral the same inequality holds near time one. If the endpoint is integral and there is no interior crossing, its fractional height in $W$ coordinates is $1-V+VT>T$, so this last period alone would not suffice.

To handle that endpoint take **two** consecutive periods in Section 2. A pair with vanishing total defect exists by grouping disjoint pairs and letting the total time grow. Formula (6) holds on $[0,2]$ and (7) uses $\{t\}$ there. When the first period ends at an integer, during the second period the fractional coordinate runs from 0 to $V<1$, giving the required strict inequality, for example at its midpoint. Thus $V<1$ is impossible at the largest parameter. We conclude
$$
                       V=1\quad\text{on }\mathcal A .
$$
In particular all near-maximizing parameters converge to a single $a_\lambda=\log K/\lambda$, and their velocities tend to one.

## 4. Independence of the weight

Fix another $\nu>0$. Evaluating the weight with exponent $\nu$ at the preceding maximizers gives $\lim K_j^+(\nu)\ge e^{\nu a_\lambda}$. Reversing the roles shows $a_\lambda=a_\nu$. Denote their common value by $-\Xi$. The reference lines of Section 1 give $\Xi\le1/2$ and $\Xi\le l$ for the stated finite cycles. By (5) at $\lambda=1$ the bound $K_0^+(1)\le e^{U-1}$ gives $\Xi\ge1-U$.

At $s<-\Xi$, monotonicity in $s$ and the maximizing parameters give $\liminf f_j(s)\ge1$. The upper bound $e^{-\lambda(\Xi+s)}$ for the limsup holds at every fixed $\lambda>0$. Let $\lambda$ decrease to zero. At $s>-\Xi$ use the same bound with $\lambda\to\infty$, together with the negative-weight limit. This proves (2). Monotonicity gives uniform convergence on compact subintervals on either side.

## 5. Strict improvement for a finite cycle

At exponent one the affine estimate in (5) permits equality with $e^{U-1}$ in the weighted maximum of $f_0$ only at $s=U-1$ with $f_{0,-}(s)=1$. But if $1-U<l$, a phase strictly between $1-U$ and $1/2$ has positive mass. In the expression for $f_{0,-}(U-1)$ this gives
$$
         f_{0,-}(U-1)
                =\int\alpha\,d\mu+\mu([0,1-U])<1
$$
for the finite nonzero cycle, since $\int\alpha\,d\mu=\mu([1/2,1))$. Thus $K_0^+(1)< e^{U-1}$ by compactness, proving strict improvement already at the first weight. $\square$

The [next note](UnitFront.md) identifies $-\Xi$ by finite-iteration tests at velocity one. A [finite check](verify_rotation_step.py) covers the ordered weights and the elementary crossing alternatives. The limit proof uses no simulation of the operator.
