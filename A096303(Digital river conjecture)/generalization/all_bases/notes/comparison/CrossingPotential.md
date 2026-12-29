# A harmonic bound from the first two clock digits

**Status.** Hand estimate for the exact comparison at a fixed base. It replaces the repeated threshold updates in [CrossingTimes](CrossingTimes.md) by a single inequality for a sum of inverse integers. The loss from the initial height enters with a factor of one half.

Use a minimal rotation orbit of a stable nonzero doubling cycle and the exact trajectories
$$
       x(t+1)=x(t)+s_b(x(t))+a-s_b(t),\qquad
                     x(t)-t+a-1\equiv 2^t p\pmod{b-1}.
$$
Use the record limits $f$ of [CriticalSpeed](CriticalSpeed.md) in equal units for time and space, with constant extension at both ends. Suppose $c$ bounds from below all coefficients allowing an increase from zero. For an integer $a_1\ge c$ and $r=e^{-\lambda}$ assume the increment bound
$$
          \Delta V_r(f)\le r^{a_1-a}\Delta V_r(t)                   \tag{1}
$$
at every integer coefficient $a$, with the mass function of [BernoulliLines](BernoulliLines.md). In particular $V_r(i/b)=(1-r^i)/(1-r^b)$ for $0\le i\le b$. Write $m=a_1-c$, $\mu=\lambda m$.

## 1. The estimate

Take integers $q,j$ with
$$
      q\ge160,\qquad 5\le j\le q/20,\qquad
           0<\lambda\le1/q,\qquad b\lambda\ge\log q+4 .
$$
All logarithms are natural. Define
$$
 H_j=\sum_{i=1}^j\frac1i,\qquad
 P(q,j)=\frac{1+\log j+0.98/q-(j/q)(4+\log(q/j))}{1+H_j}.
$$

**Theorem.** Let $U,W$ be nonnegative integers, $\lambda m\le\lambda U\le1$ and $\lambda W\le0.70$. If at any coefficient $a\le c+U-1$ there is a record limit with $f(0)\le W/b$ and $f(U/b)\ge1$, then
$$
       \boxed{\quad
       \lambda U+\frac{\lambda(W-1)}2\ \ge\
                 P(q,j)+\frac{\mu}{1+H_j} .\quad}                  \tag{2}
$$
Consequently a strict reverse inequality excludes a hit of a power $S$ by clock $US/b+o(S)$ at large orders from height at most $WS/b+o(S)$, at every fixed such coefficient. This follows by compactness and continuity, including entries at a variable clock.

## 2. One step with the same first digit

Consider all record limits at all coefficients $a=c+s$ through clock one, with arbitrary bounded normalized initial height. Use the levels $i/b$ for $0\le i\le b-1$ that lie in $[f(0),f(1))$. At each such level let $t_i$ be its last time and set
$$
      u_i=\lfloor b t_i\rfloor,\qquad z_i=\lfloor b^2t_i\rfloor-bu_i,
       \qquad d_i=s+i-u_i-z_i .
$$
The $u_i$ are nondecreasing. The last-time theorem of CriticalSpeed gives $d_i\ge0$ at **every** such level, including the last one in a group with the same $u_i$. Indeed the last time terminates in base $b$ and its digit sum is at most $s+i$. The convention on normalized phases is preserved under the removal of the two prefixes, by Section 5 there.

If $u_{i+1}=u_i$, there is a record limit from zero at coefficient $c+d_i$ which exceeds one by time one and whose last time $t_*$ at one satisfies
$$
                  \lfloor b t_*\rfloor\le z_{i+1}-z_i .            \tag{3}
$$
This is the two-prefix calculation of CrossingTimes, Section 2. More explicitly, subtract $(bu_i+z_i)/b^2$ in time and $i/b$ in space and multiply both axes by $b$. Use the last nonnegative excess through a point just after $t_{i+1}$ where the height is strictly above $(i+1)/b$ and the first two clock digits are still unchanged from $t_{i+1}$. It exists by the definition of last time. On approximating integer paths the entry excess is vanishing in the new units. The translated clock has not left its first large cell and the spatial prefix adds exactly up to the chosen point, which may be taken below height one in the original units. The point in the new coordinates has clock less than $(z_{i+1}-z_i+1)/b$. Continuing by a constant gives (3).

Applying (1) at $t_*$ using the upper grid endpoint gives
$$
  \exp(-\lambda(z_{i+1}-z_i+1))
       \le 1-(1-r^b)\exp(\mu-\lambda d_i).
$$
Since $d_{i+1}=d_i+1-(z_{i+1}-z_i)$, we obtain
$$
                e^{\lambda d_i}\ge
             (1-r^b)e^\mu+e^{-2\lambda}e^{\lambda d_{i+1}} .        \tag{4}
$$

## 3. The thresholds and the integral

Set $T_0=0$. For $1\le k\le q$ let $T_k$ be the least of $\log q+1$ and the possible values of $\lambda d_i$ at the start of **$k$ consecutive steps** with the same first clock digit. With no such start use the stated cap. These are nondecreasing and every minimum strictly below the cap is attained since the $d_i$ are nonnegative integers.

For $x\ge0$ put
$$
  n(x)=\max(\{1\}\cup\{1\le k<q:T_k\le x\}),\qquad
  \Phi(x)=\int_{\min(x,T_q)}^{T_q}\frac{dt}{n(t)} .
$$
The function $\Phi$ is nonincreasing and one-Lipschitz. At the consecutive levels of a record use the arguments $\lambda(s+i-u_i)$. A group with unchanged first clock digit can decrease $\Phi$ by at most $\lambda$. Indeed for $k$ steps the argument rises by $k\lambda$ from a value at least $\lambda d_i\ge T_k$ when $k\le q$. At $k\ge q$ the integral is already zero, using just the first $q$ steps. A change of digit cannot increase the argument. This reasoning also works on replacing $s$ by any larger number in the arguments alone.

Suppose there is a record as in the theorem. Take the levels from $W+1$ through $b-1$, in units $1/b$. They are available since $b\lambda>9$. Use $U-1$ in place of $s$. The first argument is at most $\lambda(U+W)$, and the last is at least $\lambda(b-2)>T_q$ since the last digit $u_{b-1}$ is at most $U$. There are at most $U+1$ groups. Thus
$$
           \Phi(0)\le\lambda(2U+W+1)<2.71 .                        \tag{5}
$$

For any record from zero at $c+d$ exceeding one, let $M=\lfloor bt_*\rfloor$ at its last time at one. Applying the group bound from level zero through $b-1$ gives
$$
                  \lambda M\ge \Phi(\lambda d)-\lambda .           \tag{6}
$$
Indeed the first argument is at most $\lambda d$, and if the last is below $T_q$ then $\lambda M>\lambda(b-1)-T_q>2.71$ so the result follows from (5).

Consider a realizing group for $T_k<\log q+1$. After its first step the next parameter is at least $T_{k-1}$ in scaled units. This includes $k=1$ by the last-time inequality at the terminal level of the step. By (3) and (6),
$$
                       T_k-T_{k-1}\ge\Phi(T_k)-2\lambda .           \tag{7}
$$
This holds also at a capped value, where $\Phi(T_k)=0$.

## 4. Summing the inequalities

Put $Z_i=\Phi(T_i)-2\lambda$ and $z=\Phi(0)/2-\lambda$. The integral has slope $-1$ up to $T_1$, so $2z=T_1+Z_1$ and $Z_1\le z$ by (7). For $2\le i\le q$ the exact identity
$$
                    (i-1)(Z_{i-1}-Z_i)=T_i-T_{i-1}
$$
holds also at coincident knots. By (7) this gives $iZ_i\le(i-1)Z_{i-1}$, hence $Z_i\le z/i$. Summing the same identity yields
$$
        T_j+jZ_j=2z+\sum_{i=2}^j Z_i\le(1+H_j)z .                  \tag{8}
$$
This is where the first term of the harmonic sum and the factor one half in (2) enter.

For a lower bound, iterate (4) on a group of $i$ steps. Dropping the last nonnegative term and using the geometric mean on $1,r^2,\ldots,r^{2(i-1)}$ gives
$$
 T_i\ge \log i+\mu+\log(1-r^b)-(i-1)\lambda
       \ \ge\ F(i),\qquad
       F(x)=\log x+\mu-1/(50q)-(x-1)/q .                            \tag{9}
$$
The first right side is at most the cap for $i\le q$. Also $r^b\le e^{-4}/q$ implies $\log(1-r^b)>-1/(50q)$ by $-\log(1-x)\le x/(1-x)$. The function $F$ is nondecreasing on $[1,q]$.

Regroup the integral at its knots:
$$
 T_j+j\Phi(T_j)=
      \sum_{i=j+1}^{q-1}\frac{jT_i}{(i-1)i}
                 +\frac{jT_q}{q-1}
 \ \ge\ \int_j^q F(x)\frac{j\,dx}{x^2}+\frac jq F(q)
 = F(j)+j\int_j^q\frac{F'(x)}x\,dx .
$$
Indeed each coefficient is the mass of the corresponding interval $(i-1,i]$, with the remaining tail added to the last one. Subtract $2j\lambda$ and use (8) to get
$$
                    z\ge P(q,j)+\mu/(1+H_j).
$$
Now (5) gives (2). $\square$

The [checks](verify_crossing_potential.py) exercise the exact knot identities, including repeated thresholds, and compare the integral estimate to direct rational sums. The application to physical entrances is in [HarmonicEntrance](../rivers/HarmonicEntrance.md).
