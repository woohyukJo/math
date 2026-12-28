# Sampling a doubling cycle along a moving argument

**Status.** Uniform hand bound for the first digit scale. It applies to the reference solutions in the rotation comparison, including their contacts with integer heights. The proof uses finite Fourier sums. There is no assumption of random or equidistributed input labels.

Fix $0<\gamma<\beta<1/3$ and let $b$ grow. On any cycle of doubling modulo $D=b-1$, put $\alpha_i=d_i/D$ for its phase fractions, $\epsilon_i=\lfloor2\alpha_i\rfloor$ and $\ell$ for its period. With uniform measure on the cycle take
$$
           f_0(s)=\operatorname{avg}_i(\alpha_i-\lfloor s+\alpha_i\rfloor).
$$
Set $K=\lfloor b^\beta\rfloor$, $\rho=b^{-\gamma+o(1)}$, and $V=b^{o(1)}\ge2$. For an interval $I$ of consecutive integers in $[0,b)$ take $t_i=i/b$. A rotation of the cycle in any of the assertions is allowed.

**Theorem.** Let $z$ be a real function on a subinterval of $[0,1]$ containing the $t_i$, with Lipschitz constant at most $V$. Assume it consists of $O(V)$ pieces of the following two types.

1. An affine piece of slope zero or one.
2. A piece with monotone derivative almost everywhere satisfying, for some constant $a$ on this piece,
$$
                  f_0(z+a)\le 1-\dot z\le f_{0,-}(z+a).             \tag{1}
$$

Then
$$
 \begin{split}
 \frac1b\sum_{i\in I} f_0(z(t_i)+\rho)-E
 &\le \frac1b\sum_{i\in I}\big(\epsilon_i-\lfloor z(t_i)+\alpha_i\rfloor\big)\\
 &\le\frac1b\sum_{i\in I} f_{0,-}(z(t_i)-\rho)+E,\\
          E&= b^{-\beta+o(1)}+b^{-(1-\beta)/2+o(1)}.               \tag{2}
 \end{split}
$$
In particular $E=o(\rho)$. The estimates are uniform in the additive constants, which can change the integer part of an argument by an arbitrary amount. In using (2) one may add any integers $m_i$ to the sampled arguments on **both** sides, since that subtracts $m_i$ from each summand.

## 1. Short periods and a complete sum

For $\ell\le b/K$ split $I$ into full periods and a remainder. On a full period the oscillation of $z$ is at most $V/K=o(\rho)$. Round every argument up to its maximum for the lower bound or down to its minimum for the upper one. The sum of the $\epsilon_i$ equals that of the $\alpha_i$ over a full period. This gives (2) there by monotonicity. The remainder costs $O(\ell/b)$ since the difference of individual summands is bounded independently of $z$. This case includes the zero cycle.

For $\ell>b/K$ write $\alpha_i=\{u2^i/m\}$ in lowest terms, with $m$ odd and $m\le D$. Let $e(v)=\exp(2\pi\mathrm i v)$ and $B=b/\ell$, so $1\le B<K$. We use
$$
 \left|\sum_{i=0}^{\ell-1} e(vi/\ell)e(k\alpha_i)\right|
                        \le \sqrt{m\gcd(m,k)} .                     \tag{3}
$$
For completeness, average over translations $i\mapsto i+j$ of the cyclic sum, then apply Cauchy–Schwarz in $i$. In the remaining sum of squared magnitudes enlarge the set of distinct residues $2^i$ to all residues modulo $m$. Orthogonality leaves at most $\ell\gcd(m,k)$ pairs $j,j'$ for which $m\mid k(2^j-2^{j'})$. The normalization gives (3), as in [RotationMargins, Section 2](RotationMargins.md).

The full-cycle bound on the grid sawtooth gives, for all real $s$,
$$
        |f_0(s)-(1/2-s)|,\quad |f_{0,-}(s)-(1/2-s)|
                 \ \le\ \Delta,\qquad
             \Delta=b^{1/2+o(1)}/\ell=o(K^{-1/2}).                  \tag{4}
$$
Indeed expand the translated fractional part on the grid modulo $m$. The mean differs from $1/2$ by at most $1/m$ and the coefficient at $0<k<m$ is $O(1/\min(k,m-k))$ by one cyclic difference. Use (3) and
$$
       \sum_{k\le K'}\frac{\sqrt{\gcd(m,k)}}{k}
            \le(1+\log K')\sum_{d\mid m}d^{-1/2}
            =b^{o(1)}\qquad (1\le K'\le b).                       \tag{5}
$$
The last bound follows by the product over primes, as in RotationMargins. Left limits follow by taking limits from below. The strict exponent in (4) is $\beta<1/3$.

## 2. A sum on a curved piece

For $1\le k\le K$ and a nonzero frequency $v$ modulo $\ell$, represented by $|v|\le\ell/2$, set
$$
     A_{k,v}=\frac1b\sum_{i\in I}
                    e(k z(t_i)+vi/\ell) .
$$
In this section restrict $I$ to a piece of type 2. We claim
$$
                      \sum_{v\ne0}|A_{k,v}|
                           \le b^{o(1)}\frac{\sqrt k}{B}.            \tag{6}
$$

We recall the first derivative bound used here. In the continuous time coordinate the phase is $kz(t)+vBt$. Whenever its derivative is monotone almost everywhere, of fixed sign, and has magnitude between $M$ and $3b/4$, the corresponding sum divided by $b$ is $O(1/M)$ for $M\le b$. Indeed consecutive phase differences are monotone by integration, have magnitude at least $M/b$ and are at most $3/4$. Write each summand as the difference of two consecutive ones divided by $1-e(\delta_i)$ for that phase difference $\delta_i$. Summation by parts gives the bound since $1/(1-e(x))$ has constant real part and monotone imaginary part on either sign interval, with magnitude $O(b/M)$. The endpoints cost $O(1/b)$ after normalization. These arguments use the absolutely continuous phase and allow jumps in its derivative.

Put $p=|v|B\ge1$. The derivative has absolute value at most $b/2+kV<3b/4$ for large $b$. When $p>2kV$ the bound just proved gives $O(1/p)$, with sum $O(\log b/B)$. Otherwise set $L=\sqrt p/4$. Off the interval where $|k\dot z+vB|\le L$, there are at most two pieces and they cost $O(1/\sqrt p)$. Use a monotone version of the derivative here. Endpoints of the pieces cost at most a bounded number of individual samples.

On the intervening interval $\dot z$ has constant sign and $|\dot z|\ge p/(2k)$ almost everywhere. By (1) and (4),
$$
                         |\dot z-z-a-1/2|\le\Delta .
$$
Since the derivative is within $L/k$ of a fixed number, the oscillation of $z$ there is at most $2L/k+2\Delta$, by continuity. Its duration is at most $(4L+4k\Delta)/p$. The total bound on this frequency is therefore
$$
                      O\big(p^{-1/2}+k\Delta/p\big).
$$
Summing over $1\le |v|\le2kV/B$ gives $O((\sqrt{kV}+k\Delta\log b)/B)$, proving (6) by $\sqrt K\Delta=o(1)$. In particular a speed very close to zero does not cause a large error. For each nonzero time frequency the relevant speed is bounded away from zero by its own $p/(2k)$ whenever the small-derivative interval is present.

## 3. The linear pieces

On a piece of slope zero use $O(1/p)$ for all $v\ne0$. On a piece of slope one there can be resonances at $k$ close to $|v|B$. Here we need the **sum over $k$**, weighted by the Fourier coefficients of a sawtooth. We have
$$
       \sum_{k=1}^K\frac{\sqrt{\gcd(k,m)}}k
                              \sum_{v\ne0}|A_{k,v}|
                            \le b^{o(1)}\frac{\sqrt K}{B}.           \tag{7}
$$
For $p>2k$ use $O(1/p)$ and (5). For $p<k/2$ use $O(1/k)$ with at most $2k/B$ choices. For $k/2\le p\le2k$ the geometric sum gives $O(1/(1+|k-p|))$ including an exact resonance. Bound $\sqrt{\gcd(k,m)}/k\le1/\sqrt k$. At fixed $v$, the sum over these $k$ costs $O((1+\log b)/\sqrt p)$. Sum over $|v|\le2K/B$ to obtain (7). It also holds for type 2 by (5)–(6). There are at most $O(V)$ pieces, which preserves (7) on the full interval.

## 4. The two one-sided smoothings

Use $\epsilon_i=2\alpha_i-\alpha_{i+1}$. For the lower bound increase each floor argument by $y\in[0,\rho]$ and average, using the distribution of the sum of $M$ independent uniform variables on $[0,\rho/M]$. Here $M$ is a fixed integer with $M(\beta-\gamma)>2$. For the upper bound decrease the argument with the same averaging. In the lower case the averaged summand is
$$
  \alpha_i-\alpha_{i+1}-z(t_i)-\operatorname{avg} y+
                            \operatorname{avg}\{z(t_i)+\alpha_i+y\}.
$$
The first two terms telescope in the sum at cost $O(1/b)$. Replacing the translated fractional part by its mean over the cycle would give the average of $f_0(z(t_i)+y)$, at least $f_0(z(t_i)+\rho)$. The upper case gives at most $f_{0,-}(z(t_i)-\rho)$.

For either smoothing the coefficient at frequency $k\ne0$ has absolute value at most
$$
                 \frac1{|k|}\min\left(1,\frac{M}{\rho|k|}\right)^M .
$$
This follows by integrating the fractional part and multiplying by the Fourier coefficients of the uniform intervals. The tails beyond $K$ therefore cost $O_M((\rho K)^{-M})$ uniformly. Below the cutoff, expand $e(k\alpha_i)$ minus its cycle mean in the time frequencies modulo $\ell$. The zero frequency is removed and each coefficient is at most $\sqrt{m\gcd(m,k)}/\ell$ by (3). Apply (7), including the conjugate frequencies. The normalized error is
$$
          b^{o(1)}\frac{\sqrt b}{\ell}\frac{\sqrt K}B
                      =b^{-(1-\beta)/2+o(1)} .
$$
This proves (2). $\square$

## 5. The reference arguments

If $Y$ solves the rotation rule with input $f_0$ and parameter $a$ on a single period, the function $z(t)=a+t-Y(t)+c$ in local time satisfies these hypotheses whenever $|a|=b^{o(1)}$, for any constant $c$. Indeed the velocities have size $O(1+|a|)$ by [GeometricThreshold](GeometricThreshold.md). The height is first nondecreasing and then nonincreasing, allowing either part to be absent. To see this, if a derivative is negative at an interior time $s$, for every sufficiently small $v>0$ one has $Y(s+v)<Y(s)$. The shifted curve on the remainder of this period has parameter $a+v$. By separated-cost ordering it stays below the unshifted one in the weak sense. Thus all later derivatives, where they exist, are nonpositive. Absolute continuity proves the assertion.

There are now $O(1+|a|)$ intervals of constant integer height or within open spatial strips, up to endpoints. At a constant integer height the argument is affine of slope one. In an open strip equation (1) holds with the appropriate additive constant. The derivative is monotone there. In fact the possible derivatives of $z$ at different heights are ordered by $z$ itself. After a strictly positive derivative at a point where the inclusion holds, a strictly larger value of $z$ is reached immediately, and while above the first value the derivative is at least that initial positive derivative almost everywhere. The path therefore never returns. The negative case works with the reversed order. Hence the argument is monotone on the strip and so is its derivative up to a null set, using zero derivative almost everywhere on any constant interval.

The inverse-time reference of [LinearMargins, (10)](LinearMargins.md) also works. Its argument is constant for the straight-line solution, or increasing under (1) with the appropriate shift. The [checks](verify_moving_argument.py) cover the discrete recentering, Fourier cancellation and numerical exponents. The use of the moving argument at only the lowest digit scale is in [ThirdMargin](ThirdMargin.md).
