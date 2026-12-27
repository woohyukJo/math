# A count of tuples that avoid every row test

Use $D=b-1=2^\alpha m$ with $m$ odd. Fix $0<\gamma<\min(\delta,1/4)$, a sufficiently large base, a label of length $\ell\ge b^{1/2+\delta}$, and one coefficient $A$ in [PowerRows](PowerRows.md). Put $u=b^{-\gamma}$ and enumerate the phases by $\chi_j=2^j\chi_0$, $j\bmod\ell$. Write
$$
 d_h=b^h-Dh-A,\qquad
 I_{\ell,q}=\log\frac{\ell^q}{\ell(\ell-1)\cdots(\ell-q+1)}
             \qquad (2\le q\le\ell).
$$
All logarithms without a base are natural. The quantity $I_{\ell,q}$ is the negative logarithm of the probability that $q$ independent uniform choices among the $\ell$ phases are distinct.

**Theorem.** Take $X=b^n$, $n$ sufficiently large at the given base. Test the consecutive heights
$$
          \lceil n/2\rceil+k_b\le h\le n-1                          \tag{1}
$$
for a constant $k_b$ sufficiently large at this base. Among the ordered tuples of $q$ integers in $[0,3X)$ of this label at drift $1-A$ modulo $m$, the number escaping all the row identifications is at most
$$
     \boxed{\qquad
         O_b(1)\,X^{q-(1-o_b(1))I_{\ell,q}/(2\log b)} .
          \qquad}                                                  \tag{2}
$$
Here $o_b(1)$ tends to zero as the base grows, uniformly in $q$ and the stated labels. In particular the saving in the exponent is asymptotic to $1/(2\ell\log b)$ for a pair, and to $\ell/(2\log b)$ for $q=\ell$. For $q/\ell\to\rho\in(0,1)$ the numerator $I_{\ell,q}$ is asymptotic to $\ell(\rho+(1-\rho)\log(1-\rho))$.

For the count it suffices to use just the following identification at height $h$. For each entry $x_i$ let $p_i$ be its phase index, $x_i+1-A\equiv\chi_{p_i}\bmod m$, and put
$$
          d_{i,h}=\lfloor x_i/b^h\rfloor\bmod b,\qquad
          r_{i,h}=p_i-\lfloor x_i/b^h\rfloor-1\bmod\ell .
$$
Keep entries with $d_{i,h-1}\ge\lceil ub\rceil$. A repeated $r_{i,h}$ among those entries gives a meeting at drift $d_h$. Indeed their row indices $\lfloor x_i/b^h\rfloor+1$ fit the allowance of PowerRows by the choice of $k_b$. Their remainders measured from the upper row boundary are in $[-(1-u)b^h,0]$. The tested paths use at most $b^h$ steps each. The times can differ between the entries.

## 1. The same restriction on actual exits

Use $a_*>0$ fixed with $a_*\equiv-A\bmod D$ and let
$$
         2X\le J\le3X,\qquad J\equiv a_*\bmod D,\qquad
                  S_J=A_{\mathcal R}(a_*,(J-a_*)/D)
$$
be the natural exit set of [ExitDigits](ExitDigits.md). Outside $O_b(n^{57D+1}\log(2+n))$ indices $J$ **every** ordered choice of $q$ distinct members of $S_J$ must escape all the tests in (1). For a set of $n$ of positive lower density the exceptional bound improves to $O_b(n)$.

For this, use [SmallerDrifts, Sections 1–2](SmallerDrifts.md) at power $X$ with only the $O(n)$ test drifts in (1). They are all in the permitted progression since $d_h\le X/b$, and the indicated $J$ are in range. The proof with one required orbit suffices without any counterexample hypothesis. The separation is through the first exits at $b^{(J-d_h+1)/D}$. All row identifications here occur strictly below those exits, as the local positions through the tests are $O_b(X^2)$ by the step sizes. The two choices of starting rank there give the two exceptional bounds. In particular if $q$ permanent classes exist at some drift $e<a_*$, these sets really do contain $q$ elements for every sufficiently large $J$.

There is an additional restriction if the set already contains many points very near the origin. Suppose that $r$ distinct such points are below $\epsilon_b b^{\lceil n/2\rceil+k_b}$, with $\epsilon_b$ from PowerRows. They are in row zero at every test, hence have distinct phase indices. Fix these indices. Put
$$
             t=\lceil ub\rceil,\qquad a=(\ell-r)\lceil b/\ell\rceil,\qquad
 M_r=\min\{b,\max(t,a)+\sqrt{b\min(a,t)}\}
                                                                    \tag{3}
$$
The number of possibilities for any additional point of a specified phase is $O_b(X^{(1+\log_b M_r)/2})$. For $r=\ell$ this is at most $O_b(X^{1-\gamma/2+o_b(1)})$.

Indeed read high digits first. After position $h$ call the prefix open if the new quotient at $h$ avoids the $r$ forbidden corrections, restricted otherwise. From a restricted prefix the next digit must be among the $t$ small digits. Given any prefix, at most $a$ choices for the next digit make the next prefix open, by counting allowed residues of that digit. Thus the counts $O,R$ of open and restricted prefixes satisfy
$$
                O'\le a O+\min(a,t)R,\qquad R'\le b O+tR .
$$
When $a>0$ the weighted count $O+\sqrt{\min(a,t)/b}\,R$ increases by a factor at most $\max(a,t)+\sqrt{b\min(a,t)}$. When $a=0$ all digits after the first tested one and down through the digit below the last test must be small. The trivial bound $b$ per digit is always available. There are $n/2+O_b(1)$ tested digits and $n/2+O_b(1)$ untested digits, proving (3)'s consequence. In particular this count does not use the same digit twice as an independent choice.

## 2. Exposing consecutive digits

For (2) bound the count on $[0,b^{n+1})^q$ with a prescribed vector of phase indices, **ignoring** the congruences that define them. Sum at the end over at most $\ell^q$ vectors. This avoids any independence assumption about actual phases. Use independent uniform digits on the enlarged box and first expose just the masks saying which digits are small, meaning less than $t=\lceil ub\rceil$. The masks are independent with probability $t/b\le2u$ of a small digit. Given the masks, digits are independent uniforms on the respective sets.

At test $h$ impose distinctness only for rows whose digits at $h-1,h,h+1$ are all large. Let $s_h$ be their number. All the tests can be imposed in descending order, including consecutive positions. We give two conditional bounds for avoiding identifications, according to the size of $q$. Write $I_{\ell,0}=I_{\ell,1}=0$.

### Small tuples, $2\le q\le\ell^{2/3}$

Conditional on the masks and success at all higher tests, the probability of distinctness at $h$ is at most
$$
       \exp\left(-\big(1-O(u+q/\ell)\big)
                                    \binom{s_h}{2}/\ell\right).     \tag{4}
$$
We prove this by imposing the pair exclusions at this test one at a time. When checking a particular pair expose all other rows and everything above $h+1$ in the pair. For each remaining conditioning with positive probability, the two pairs of digits at $h+1,h$ initially have independent laws uniform on the large digits. The imposed tests place restrictions on these laws. Only tests $h+1,h$ can depend on the four digits, since the masks have been fixed. At $h+1$ the two rows may have to avoid each other, and at either test they may have to avoid up to $q-2$ given values. The exclusion between them at $h$ has not yet been imposed.

Before these restrictions each individual corrected residue at either test has maximum mass at most $3/\ell$, by conditioning on any higher digits. At $h$ it is within $O(u+1/b)$ of uniform in total variation. Indeed with two unrestricted digits the numerator runs over $b^2$ consecutive integers, an error of at most $\ell/b^2$ in total variation. Conditioning both digits to be large changes the law by at most $2t/b$ in this distance. The maximum-mass bound uses just the current digit, so it holds even if $\gcd(b,\ell)>1$.

The two rows consequently agree at $h$ with probability at least $(1-O(u+1/b))/\ell$ before the restrictions. To see this, average the mass function of the first row against the second and use its maximum bound for the error from replacing the latter by uniform. Each forbidden value at either test for one row costs at most $9/\ell^2$ from this probability by independence of the other row. A required exclusion between the two rows at $h+1$ also costs at most $9/\ell^2$, by conditioning first on the higher digits and then on the two digits at $h$. Dividing the remaining probability by the probability of the imposed restrictions can only increase it. Averaging and multiplying the successive avoidance bounds proves (4).

### Larger tuples, $\ell^{2/3}<q\le\ell$

Conditional on the higher digits as well as the masks, the $s=s_h$ tested residues are independent and each has largest mass at most $3/\ell$. We claim an avoidance bound
$$
                             \exp(-I_{\ell,s}+O(\log\ell)).          \tag{5}
$$
Add $\ell-s$ independent uniform rows. On successful injection of the original rows the probability of completing a bijection is $(\ell-s)!/\ell^{\ell-s}$. It suffices to bound the probability $p$ of a bijection with all $\ell$ rows by $\exp(-\ell+O(\log\ell))$ since $\log(\ell!)=\ell\log\ell-\ell+O(\log\ell)$ by integral comparison.

Here is a proof allowing nonidentical row distributions $\pi_i$. Assume $p>0$ and condition on a bijection. Reveal its values in a random order, with independent uniform priorities on $[0,1]$. Given the order and the earlier values let $\nu_i$ denote the conditional distribution of row $i$ under the bijection constraint. If $A_i$ is the set of remaining values, concavity of $\log$ gives
$$
   \mathbb E_{\nu_i}\log(\pi_i/\nu_i)\le\log\pi_i(A_i).
$$
Summing the left sides in expectation gives $\log p$ by the product rule for conditional probabilities. Fix now the whole bijection and the priority $v$ of row $i$. Its assigned value $x_i$ is always available, and each other value is available with probability $1-v$. By concavity again the expected log of available mass is at most
$$
 \int_0^1\log(1-v+3v/\ell)\,dv
      =-1+\frac{(3/\ell)\log(\ell/3)}{1-3/\ell}.
$$
This includes the average over $v$. Summing over rows proves (5).

## 3. Removing the conditioning

Write $H$ for the number of tests, $H=n/2+O_b(1)$, and $Z$ for the total number of small digits in the $q(H+2)$ mask positions used by these tests. Thus
$$
           \sum_h (q-s_h)\le3Z,\qquad
     \mathbb E e^{w Z}\le\exp(2u q(H+2)(e^w-1))\quad(w\ge0).          \tag{6}
$$
At fixed masks multiply the conditional bounds in descending order. For small tuples $\binom{q}{2}/\ell=(1+O(q/\ell))I_{\ell,q}$ and losing $q-s_h$ rows costs at most $(q-s_h)(q-1)/\ell$ in the exponent of (4). Thus (6) costs $O(u H q(q-1)/\ell)$, absorbing the two end positions for $H\ge2$. For larger tuples with $q\le\ell/2$ the cost in (5) is bounded by $2(q-s_h)q/\ell$ since $-\log(1-q/\ell)\le2q/\ell$. The accumulated $O(H\log\ell)$ error of (5) is $o_b(H I_{\ell,q})$ as $I_{\ell,q}\gg\ell^{1/3}$ here.

For $q>\ell/2$ put $w=(\log(1/u))/6$. We have
$$
              I_{\ell,q}-I_{\ell,s}
                 \le w(q-s)+\ell e^{-w} .
$$
Indeed the sum of all excesses above $w$ in $\log(\ell/i)$, $1\le i\le\ell$, is bounded by $\int_0^{\ell e^{-w}}\log(\ell e^{-w}/x)\,dx$. Apply (6) at $3w$ to pay for the first term. The total error is $O(H(\ell u^{1/6}+q\sqrt u+\log\ell))=o_b(H I_{\ell,q})$.

In all cases the probability is at most $\exp(-(1-o_b(1))H I_{\ell,q})$. Multiplying by the volume of the enlarged box and the number of phase vectors proves (2). $\square$

The result is a count in the full space of tuples. No distribution on the actual natural exits is asserted. A collection of $O_b(X)$ such sets could lie entirely inside the exceptional family. The [integer checks](verify_row_tuples.py) compare digit masks, conditional collisions, injection counts and the prefix bound in (3).
