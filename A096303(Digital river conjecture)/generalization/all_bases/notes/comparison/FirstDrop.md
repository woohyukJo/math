# A one-third drop at the first rotation

For $B=2^{24}\le b<2B$ and $2\le P=b/\ell<48$ on a nonzero stable label, take the centered field with $K=88$ of [CosetEnergy](CosetEnergy.md). We first obtain the estimates
$$
       .077<p_1<.087,\quad .118<d_1<.128,\quad
                    d_2<.0225,\quad q_2-1>.0018 .                 \tag{A}
$$
Indeed use [RotationAreas](RotationAreas.md) with $E=48/(6\sqrt B)$ and $E_2=48^2/(12B)$ from CosetEnergy, (3), and keep its bound $.035$ for the affine error. The [rational checks](../rivers/verify_uniform_entrance.py) verify the first integral estimates anew. The remaining areas use exactly the same two factors and the same intervals as RotationAreas. This calculation uses only the full means and can precede the moving-argument comparison.

The following stronger drop also applies under the original hypotheses on the first sign interval. Use the continuous nonincreasing centered field $f$ with $f(x+1)=f(x)-1$ and $|f(x)-(1/2-x)|\le d\le .035$. Write $G=Rf$ and use the endpoints $p=p_1,q=q_1$ of [RotationIteration](RotationIteration.md). Assume $.077<p<.087$ and $.118<d_1=1+p-q<.128$.

**Lemma.** For every $x\in\mathbb R$ and $\theta>0$,
$$
                         G(x)-G_-(x+1+\theta)\ge 1/3.               \tag{1}
$$

Put $L=1+(1-2d)/(.587+d)$. By [ReturnSeparation, Section 1](ReturnSeparation.md) the positive speed is at least $1/k$ at $p-s$ if $0<s\le.1$ and $(L^k-1)s>1$, using the seam-to-seam count of [RotationAreas](RotationAreas.md). We keep the part of the initial descending period after the last possible wait.

Let $q_0$ be the largest zero of $f$, and $0<s\le .106$. At cost $a=q+s$, start at height one at the time seam. There is no upward crossing of one, since $a>q_0$. Put $t_0=1+q_0-a$, which is in $(0,1)$. If the lower integer has not yet been reached at $t_0$, then $\xi=a+t-y$ is at least $q_0$ there. Until the next seam or the first hit, $\xi'\ge1-f(\xi)$, including at the upper integer. If no hit occurs let the final argument be $1+p+u_1$. With $\phi=1/(1-f)$,
$$
 \int_{1+p}^{1+p+u_1}\phi\ge 1-t_0-\int_{q_0}^{p+1}\phi
             =a-q=s,\qquad u_1\ge (1.577-d)s .
$$
Here $\phi(z)\le1/(z+.5-d)$ in the last integral and $\int_{q_0}^{1+p}\phi=q-q_0$. Each later full period without a hit increases $u$ by at least the factor $L$ of ReturnSeparation, since the argument after the seam is $p+u$ as long as the strip is unchanged. Thus
$$
       L^{k-1}(1.577-d)s>1+s-.118
          \quad\Longrightarrow\quad -G_-(q+s)\ge1/k .
$$
Indeed the free end argument at time $k$ would exceed $1+q+s$, forcing the hit. The lower integer cannot be lost upward. Repeat from the integer above the current height at each multiple of $k$, or compare at a slightly smaller cost still passing the strict test. These give the claimed one-sided bound.

Using $d=.035$ suffices. A positive radius $.09$ and a negative radius $.106$ give magnitude at least $1/3$ on their respective sides. Radius $.01$ gives magnitude at least $1/6$ on each side. For opposite weak signs the two signed distances $p-x$ and $x+1+\theta-q$ sum to $d_1+\theta>.118$. If neither large radius is reached then both small ones are exceeded, giving (1). For two strictly positive or two strictly negative values use the linear and geometric inequalities of [LayeredProfile, Section 1](LayeredProfile.md), giving at least $.5-d$. This proves the lemma. $\square$
