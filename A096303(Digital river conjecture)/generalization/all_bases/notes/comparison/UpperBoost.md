# A weighted upper bound between speeds $b$ and $b^2$

Let $b$ tend to infinity, $D=b-1$, $s=s_b$, $P=b^h$. Consider **nonnegative upper portions** with no phase constraint,
$$
                       x(t+1)\le x(t)+s(x(t))+a-s(t).               \tag{1}
$$
We use consecutive nonnegative integer clocks and integer coefficients. For fixed $0<\epsilon<1/100$ put
$$
 L=\log b,\quad A=(1-\epsilon)b^2,\quad
          \psi(a)=\epsilon+(1+5\epsilon)L\,a/b^2-\epsilon L(a/b^2)^2.
$$

**Theorem.** For all sufficiently large $b$ depending only on $\epsilon$, $0\le a\le A$, $p=1,2$, a portion in $[0,P/b^p]$ starting at any height in $[0,P)$ has increase, in units of $P$, at most
$$
                (1+o_b(1))\, b^{1-p}\exp\psi(a)+o_h(1).              \tag{2}
$$
Here $h\to\infty$ first at the given base. One can stop at the peak. In particular if $a\log b/b^2\to c\ge0$ on such a sequence, the upper limit of the increase on $[0,P/b]$ in units of $P$ is at most $e^c$, by letting $\epsilon$ decrease. A [matching lower bound](HigherSpeed.md) is available from aligned clock zero.

The method uses two normalizations of a clock interval. When the velocity in the first normalization is large we change the relative number of digits removed in time and space. A single minimization gives a compatible exponential bound in the two normalizations. This avoids a loss when a comparison changes scale.

## 1. The two weights

Retain $S_h(x)=s(x\bmod P)+\lfloor x/P\rfloor$, $\mu(\lambda)$, $\rho_{\lambda,l}$ and $V_{\lambda,l}$ from [WeightedBoost, (4)](WeightedBoost.md), with $K=60$ and $V_\lambda=V_{\lambda,K}$. We prove (2) with the larger digit $S_h$ on the right of (1). Denote the mean and variance of $j$ with probabilities proportional to $e^{-\lambda j}$ on $0\le j<b$ by $\nu(\lambda),v(\lambda)$.

Put $\lambda_0=(1+5\epsilon)L/b^2$, $\kappa=2\epsilon L/b^4$. For $p=1,2$ define
$$
 \begin{split}
 \Psi_p(a)&=\min_{0\le\lambda\le 2L/b^2} H_{p,a}(\lambda),\\
 H_{p,a}(\lambda)&=\epsilon+a\lambda+
       \frac{(\lambda-\lambda_0)^2}{2\kappa}-(p-1)\log(b\mu(\lambda)).
 \end{split}                                                       \tag{3}
$$
Its derivative is $a+(\lambda-\lambda_0)/\kappa+(p-1)\nu$ and its second derivative is $1/\kappa-(p-1)v$, between $(1-O(\kappa b^2))/\kappa$ and $1/\kappa$. For the range in (2) each minimizer $\lambda_p(a)$ is interior. We have
$$
            \Psi_1(a)=\psi(a),\qquad
            \Psi_2(a)=\psi(a)-L+O(L/b) .                             \tag{4}
$$
Indeed $\log\mu=O(L/b)$ throughout. For $\lambda=\lambda_p(a)$, $p'\in\{1,2\}$ and an admissible change $a\mapsto a+d$, put
$$
          \delta=d+(p'-p)\nu(\lambda),\qquad
                            \lambda'=\lambda_{p'}(a+d).
$$
The derivative of $H_{p',a+d}$ at $\lambda$ is $\delta$. Consequently
$$
 \begin{split}
   \Psi_{p'}(a+d)&\le \Psi_p(a)+\lambda d-(p'-p)\log(b\mu(\lambda))
                                                    -\kappa\delta^2/2,\\
   \lambda'-\lambda&=-\kappa\delta(1+O(\kappa b^2)).                \tag{5}
 \end{split}
$$
The first estimate follows by trying $\lambda-\kappa\delta$ in (3), using the upper bound on the second derivative. We need it only for $|d|\le30b$, for which this trial is interior.

## 2. Two preliminary bounds

Let $U_p(a)$ be the limsup in $h$ of the supremum of the increase of $V_{\lambda_p(a)}(x/P)$ over the indicated portions with $S_h$ and starting height less than $P$. Uniformly over the possible weights, we claim
$$
  U_p(a)\le
   \begin{cases}
     b^{1-p}(1+o_b(1)),&0\le a\le100b,\\
     b^{2-p}(1-\epsilon+o_b(1)),&0\le a\le A.
   \end{cases}                                                     \tag{6}
$$
Both bounds also apply to ordinary normalized displacement. We give the second one first.

Use the weight $r^{s(j)}$ with $r=\exp(-1/A)$, and $W=\sum_{j=0}^D r^j=b(1+O(1/b))$. Up to a first attempted crossing of $3bP$, $S_h(x)\le s(x)+3b$. For a spatial integer $z\in[0,b^2P)$, call it good if for all integers $0\le x<z$,
$$
                         s(x)\le s(z)+5D+(z-x)/b .
$$
An exception requires $z\bmod b^k<bDk$ for some $k\ge6$, by the highest differing place between $x,z$. The total exceptional weight is at most
$$
                  W^{h+2}\sum_{k\ge6}\frac{bDk}{W^k}=O(b^{-2}W^h)
$$
by summing the free higher digits. A step of length $l>0$ at $t$ crosses good levels of total weight at most
$$
 \begin{split}
 l\exp((-s(x)+5D+l/b)/A)
 &\le r^{s(t)}\exp(1+O(1/b))\,l\exp(-(1-1/b)l/A)\\
 &\le (1+O(1/b)) A\,r^{s(t)} .
 \end{split}
$$
This follows from the increment bound in (1) with $S_h$. Every good level strictly above the initial height up to the peak must be crossed. The total clock weight is at most $W^{h-p}$. Each complete spatial interval of length $P/b$ in this range contributes at least $(1-O(1/b))W^{h-1}$ before the exclusion, since its prefix has digit sum $O(b)$. Discard at most two partial intervals at the ends, truncating at $3bP$ if necessary. Dividing by $W^h$ shows that the increase in units of $P$ is at most $(1+O(1/b))A/W^p+O(1/b)$. This excludes $3bP$. Since $\rho_{\lambda,K}=1+O(L/b)$ in this range, the second part of (6) follows.

For $a\le100b$ use a spatial pivot at the next multiple of $P/b^{p+1}$ above the input. Charge at most $P/b^{p+1}$ for reaching it. On any continuing excess before a first crossing of $3P$ the digits of $S_h$ are ordinary. By subadditivity the coefficient for the excess is at most $104b$, and its entry is $O_b(h)$. Apply [SpeedBCeiling, (7)](SpeedBCeiling.md) with spatial unit $P/b^{p-1}$ and clock unit $P/b^p$. For clarity, (2) and (7) there apply with any fixed constant in place of four and two in their coefficient bounds. In its Section 3 the maximum argument covers $1+a/b$ through $b^{1/10}/2$, and $f(1+a/b)=1+O_C(b^{-1/12})$ for $0\le a\le C b$. The short grid and next-pivot proof of (7) at zero initial allowance changes the coefficient by at most $2b$ in magnitude during this period. An upper bound by a larger coefficient is permissible. Thus we obtain the first estimate of (6) and exclude the proposed crossing.

## 3. Choice of normalization at a maximum

Suppose
$$
                 M=\max_{p,a} U_p(a)\exp(-\Psi_p(a))>1
$$
at an arbitrarily large base, and take an attaining $p,a$. By (4) and (6) $100b<a<A-100b$ for large bases. Indeed $\psi(a)\ge\epsilon$ throughout and $\psi(a)>(1+\epsilon)L$ in the last $100b$ of this range. Put $G=M\exp\Psi_p(a)$ and $G_1=M\exp\Psi_1(a)$. Then
$$
          e^\epsilon\le G_1\le (1-\epsilon/2)b
$$
eventually by (4) and (6). Use
$$
  p'=\begin{cases}1,&G_1\le\sqrt b,\\2,&G_1>\sqrt b,\end{cases}
   \qquad R=b^{p-p'},\qquad g=RG .
$$
For all large bases either
$$
              1+\epsilon/2\le g\le 2\sqrt b
          \quad\text{or}\quad
             1/(2\sqrt b)\le g\le1-\epsilon/3 .                    \tag{7}
$$
In particular we never need a variance estimate for an almost exact unit displacement.

Take portions approaching the supremum along a sequence of heights. Write $y(t)$ for the running maximum in units of $P$, with constant extensions through the entire clock interval before entry and after the last input, using the initial value at the first end. Stop at a peak. The total weighted increase tends to $G$. Constants and errors below are uniform at fixed base over the finitely many grids. We may first pass to a subsequence for all grid data including the integer prefix indices.

Use a time grid of depth $k$, $10\le k\le22$, and spatial grid of depth $l=k+p-p'$. Write $N=b^k$, $N'=b^l=RN$. On a time cell $[jP/(Nb^p),(j+1)P/(Nb^p)]$ with endpoint maxima $y_0,y_1$, set
$$
    Z=N'(y_1-y_0),\quad q=\lfloor N'y_0\rfloor,\quad
    d=S_l(q)-s(j),\quad w=e^{-\lambda s(j)}/\mu^k,\quad
    w'=e^{-\lambda S_l(q)}/\mu^l ,
$$
where $\lambda=\lambda_p(a)$ and $\mu=\mu(\lambda)$. Thus $|d|\le30b$, $w,w'=1+O(L/b)$. In particular the new coefficient $a+d$ is in the range of the maximum.

**Local upper estimate.** Put $\zeta_i=N'y_i-q$ for $i=0,1$. With $S_{h-l}$ for the signed digit extension on the shorter length, the excess over $qP/N'$ on nonnegative inputs has upper coefficient $a+d$ after removing the clock origin. Indeed for all $v\ge0$,
$$
                         S_l(q+v)\le S_l(q)+v .
$$
Use the last nonnegative portion in the cell up to the new maximum if it increased. Its entry is at most $\zeta_0$ in local units, or $o_h(1)$ for a crossing step. Its clock lies in a whole period for normalization $p'$ since $l+p'=k+p$. Starting and ending partway through that period is allowed. A crossing directly at the last output costs only $o_h(1)$ as well. Thus
$$
  V_{\lambda',K}(\zeta_1)-V_{\lambda',K}(\zeta_0)
       \le M e^{\Psi_{p'}(a+d)}+o_h(1),\qquad
                          \lambda'=\lambda_{p'}(a+d).               \tag{8}
$$
There is no entry issue at an exact grid boundary since the initial fractional part is in $[0,1)$ and crossing entries are strictly below one. If there is no increase (8) is automatic. Its right side is $g(1+O_\epsilon(L/b))+o_h(1)$ by (3)–(5). In particular $Z\le 2g$ for sufficiently large heights, since the density is uniformly $1+O_\epsilon(L/b)$ up to $2g+2$.

## 4. A cost for different prefixes

Subdivide initially into all cells of time depth ten. If $\lfloor N'y/b\rfloor$ is constant between the two endpoint maxima, keep the cell as regular. Otherwise subdivide into $b$ time cells, applying the same test at the new depths. Leave a failed cell at depth 22 unresolved.

By monotonicity the number of primary cells divided is $O(1+N_0 g/b)$ where $N_0=b^{10}$. Indeed their endpoints cross multiples of $b$ in spatial grid units. Within a divided cell the total advance in the new units is at most $2bg$, so at most $2g+1$ children require another division or are unresolved. Consequently the sum of $1/N$ on nonprimary leaves is $O((1+g)/b)$, and on unresolved leaves it is
$$
                          O(((1+2g)/b)^{13})=O(b^{-6}).
$$
The implied constant includes the first-level counting bound. We also have $\sum w/N=1$ over all leaves.

On a regular leaf the weight identity of [WeightedBoost, (11)](WeightedBoost.md) gives
$$
             R\,\Delta V_{\lambda,K+l}(y)
                         =(w'/N)\Delta V_{\lambda',K}(\zeta)
                         +(w'/N)\Delta(V_{\lambda,K}-V_{\lambda',K})(\zeta).
$$
Here and below $\Delta$ means final value minus initial value on the indicated cell. The first term by (5) and (8) is at most
$$
    (w/N) g\exp(-\kappa\delta^2/2)+o_h(1),\qquad
                         \delta=d+(p'-p)\nu(\lambda) .             \tag{9}
$$
In particular the change of grid ratio $R$ is exact in this expression. The factor $\mu^{k-l}$ from the two weight normalizations and the term involving $\log(b\mu)$ in (5) leave precisely $R$.

We bound the sum of the second terms in absolute value **after summation** by
$$
                     o_b(\kappa b^2 g).                            \tag{10}
$$
Here are details for the different velocity ranges in (7). As in WeightedBoost, (14), let $\phi(z)=\partial_\lambda V_\lambda(\{z\})$. This is periodic and $O(b)$ in magnitude. On $[0,2g+1]$, the derivative of $V_\lambda$ is $\phi+O((1+g)^2)$ and the second derivative is $O(b^2+(1+g)^3)=O(b^2)$. These are derivatives with respect to the parameter and follow by summing complete periods of weights $e^{-\lambda i}$ and differentiating the last partial period. By (5) we obtain
$$
 \Delta (V_{\lambda,K}-V_{\lambda',K})(\zeta)
       =\kappa\delta\big(\phi(N'y_1)-\phi(N'y_0)\big)
                 +O(\kappa b(1+g)^2+\kappa^2 b^4).
$$
For the leading term on nonprimary leaves the length bound gives total $O(\kappa b(1+g))$. On the primary grid the total variation of $s(j)$ is $O(N_0)$ and that of $S_l(q)$ is $O((1+g)N_0)$. Indeed $q$ is nondecreasing and its total increase is $O(gN_0)$, and positive changes of the digit function on consecutive integer indices are at most one. The possible initial value adds $O(b)$. The same variation bound follows for $w'\delta$, using $\lambda b=o(1)$. Sum by parts on the regular strings, with endpoints costing $O(\kappa b^2/N_0)$ per string and with $O(1+gN_0/b)$ strings. Thus all parameter-change terms together cost
$$
                      O(\kappa b(1+g)^2+\kappa^2 b^4).
$$
The ratios to $\kappa b^2g$ tend to zero, since $(1+g)^2/(bg)=O(b^{-1/2})$ and $\kappa b^2/g=o(1)$. This proves (10).

The unresolved leaves cost $O(g b^{-6})$ after multiplication by $R$, since $Z\le2g$. Also $\Delta V_{\lambda,K+l}$ may be replaced by $\Delta V_\lambda$ at total cost $O(b^{23-K})$, using agreement on the depth-$K$ grid. Summing (9), taking the limit in height and using $\kappa b^2=o(1)$ now gives
$$
                 \sum_{\rm regular} \delta^2/N=o_b(b^2),           \tag{11}
$$
since the left-hand displacement after multiplication by $R$ tends to $g$. All the sums may use the constant prefix data on the chosen subsequence. Monotonicity of the running maximum and the uniform density bounds on its range were used also on partial leaves.

## 5. The residue gives the opposite bound

At the primary grid endpoints write $Y_j=RN_0 y_j$ for the position in local units, and set
$$
                      z_j=Y_j-j+(p'-p)\nu(\lambda) .
$$
For the corresponding primary input, $\delta$ is congruent to $z_j$ modulo $D$ up to a rounding error less than one, by $S_l(q)\equiv q$ and $s(j)\equiv j\bmod D$. Its step in $z$ lies between $-1$ and $2g$ by (8). For sufficiently large heights the net change of $z$ has magnitude $\gg_\epsilon N_0(1+g)$, because $Y_{N_0}-Y_0=N_0 g(1+O(L/b))+o_h(1)$ and (7) excludes the unit range.

The middle thirds of the periods of length $D$ in this net change have total length $\gg_\epsilon N_0(1+g)$. The divided cells can cover at most $O((1+g)(1+N_0 g/b))$ of this length. Every remaining third, or portion of a third, must be traversed by regular primary steps. As each step has magnitude at most $1+2g=o(b)$, at least a fixed positive fraction depending on $\epsilon$ of all primary indices are regular with $|\delta|\ge b/5$. This contradicts (11).

We conclude $M\le1$. Equations (4) and (6), with the density $1+O(L/b)$ on the relevant spatial range, prove (2). $\square$

The [checks](verify_higher_speed.py) use both directions of the change in normalization, including the center of the congruence in Section 5. They do not estimate the asymptotic cutoff.
