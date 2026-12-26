# Geometric contraction of the cost interval

Let $p_j,q_j,f_j$ and $\Lambda(\mu)$ be as in [RotationIteration](RotationIteration.md), for any probability distribution $\mu$ on the circle invariant under doubling. Put
$$
 L=\inf_s\int\{s+x\}\,d\mu(x),\qquad
 U=\sup_s\int\{s+x\}\,d\mu(x),\qquad
 c=\frac{1+U-L}{4}.
$$
Then the interval in (3) of that note satisfies
$$
 \boxed{\quad 0\le1+p_j-q_j\le c^j(1+p_0-q_0)\le2^{-j}.\quad} \tag{1}
$$
For uniform measure the factor is $1/4$. In particular the number of scales needed for a fixed normalized cost margin $\epsilon$ in [AllDepthThreshold](AllDepthThreshold.md) is $O(1+\log(1/\epsilon))$. This does not give an explicit lower cutoff on the radix, since transferring the limiting velocities to integer comparisons still uses compactness.

## 1. Exponential bounds survive averaging

Consider one application $Rf$ of the operator in RotationIteration. If
$$
 f(s)\ge -A e^{\lambda s}
$$
for all real $s$ with $A,\lambda>0$, then $Rf(a)\ge-A e^{\lambda a}$. Indeed for a solution of (1) there,
$$
 \dot y\,e^{\lambda\{y\}}
 \ge -A e^{\lambda a}e^{\lambda\{t\}} .
$$
The primitive of $e^{\lambda\{y\}}$ is its period average times $y$ plus a bounded function. It is locally Lipschitz and differentiable off the integers. Its composition with $y$ has the indicated derivative almost everywhere, since the derivative of $y$ is zero almost everywhere on its integer level sets. Integrate over $n$ whole periods, divide by $n$ and by the positive period average, and take limits. The bounded error is uniform in the initial height.

Likewise $f(s)\le A e^{-\lambda s}$ implies $Rf(a)\le A e^{-\lambda a}$. Multiply by $e^{-\lambda\{y\}}$ and integrate. At noninteger heights use the left limit of the bound on $f$. At integer heights the inequality holds almost everywhere because the derivative is zero there. Both assertions pass to the right-continuous representative.

Here $L-s\le f_0(s)\le U-s$. The inequalities
$$
 s-L\le e^{\lambda(s-L)-1}/\lambda,\qquad
 U-s\le e^{\lambda(U-s)-1}/\lambda
$$
give two families of preserved bounds. Taking the optimal $\lambda>0$ at each point yields
$$
 -(s-L)_+\le f_j(s)\le (U-s)_+\qquad(j\ge0). \tag{2}
$$
The constants do not grow with the number of scales.

## 2. Using both sides of the excursion

Write $p=p_j$, $q=q_j$, $p'=p_{j+1}$ and $m=1+p'-q_{j+1}$. Set
$$
 A=U-p',\quad B=1+p'-L,\quad x=p-p',\quad y=p'+1-q.
$$
All four numbers are nonnegative. Indeed $p'\le p_0\le U$, $1+p'\ge q_0\ge L$. We have $A+B=1+U-L\le2$ and $x+y=1+p-q$. For $\phi$ of RotationIteration at this step, (2) gives
$$
 m=\int_q^{p'+1}(1-\phi(s))\,ds\le\frac{B}{1+B}y . \tag{3}
$$
If $B=0$, this proves the assertion. If $A\ge1$ then
$$
 \frac{B}{1+B}\le\frac{A+B}{4}
$$
by $4B\le(1+B)^2$. This also suffices.

Suppose $0\le A<1$. The bound (2) applied on a neighborhood of $p'$ excludes an initial waiting period in the construction of RotationIteration. Thus $\int_{p'}^{p'+1}\phi=1$, and the same excursion has the bound
$$
 m=\int_{p'}^p(\phi(s)-1)\,ds\le\frac A{1-A}x.
$$
At $A=0$ we are done. Otherwise solving the two bounds for $x,y$ and adding gives
$$
 x+y\ge m\left(\frac{1-A}{A}+\frac{1+B}{B}\right)
      =m\left(\frac1A+\frac1B\right)\ge \frac{4m}{A+B}.
$$
This proves the contraction at one step and hence (1). $\square$

A slightly stronger individual bound is $m\le AB(x+y)/(A+B)$ in the last case. The point of (1) is that the same factor works from the first scale on, without having to locate the next threshold first.
