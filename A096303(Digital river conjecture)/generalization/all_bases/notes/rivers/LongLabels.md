# How many bases have a cycle longer than the present bound?

Write $M_b$ for the maximum period of doubling modulo the odd part of $b-1$, taking $M_b=1$ when that part is one. In [CoefficientSweep](CoefficientSweep.md) the hand argument gives every meeting on every label when $M_b\le c b/\log b$ and $b$ is sufficiently large, for an absolute constant $c>0$.

For fixed $c,\kappa>0$ consider
$$
             E_{c,\kappa}(X)=
           \#\{3\le b\le X:M_b>c b/(\log b)^\kappa\}.
$$
The case $\kappa=1$ measures what is left by the period bound. The set counts bases with a long label. It makes no assertion of nonmeeting on that label.

**Hand calculation.** With $Y=\log\log X$, $Z=\log Y$ and Euler's constant $\gamma$,
$$
 \boxed{
    E_{c,\kappa}(X)=\frac{X}{\log X}
         \exp\left((2e^{-\gamma/2}\sqrt\kappa+o(1))\,
                                  \frac Y{\sqrt Z}\right) .}       \tag{1}
$$
The upper estimate uses only classical prime estimates. The lower estimate for actual orders uses the prime-index bound of Kurlberg and Pomerance together with the recent Dedekind zeta theorem, specified in Section 3. Even without that input the two bounds below apply with the maximum period replaced by $\lambda(b-1)$, the exponent of the group of units. This is a separate arithmetic calculation. The upper bound on the number of possible exceptions to the digital river argument uses no part of the lower estimate.

## 1. A weighted sum over primes

Choose either $y=Y/Z$ or $y=YZ^4$ and put
$$
                  Q=\prod_{q\le y}q,\qquad
               g(p)=\gcd(p-1,Q),\qquad s=a/\sqrt Z ,
$$
where $p,q$ denote primes and $a>0$ is fixed. We claim
$$
             \sum_{p\le X}\frac{g(p)^{-s}}p
                   =\left(\frac{e^{-\gamma}}a+o(1)\right)
                                  \frac Y{\sqrt Z}.                \tag{2}
$$
The same holds when the range is restricted to
$$
                 \exp(Y^4)<p\le X^{1/Y^3}.                          \tag{3}
$$
Indeed the omitted unweighted reciprocal sum is $O(\log Y)$ by Mertens' theorem.

Use the uniform estimate of Norton and Pomerance in [M. Ram Murty and V. Kumar Murty, Lemma 2.1](https://hrj.episciences.org/8343/pdf#page=3),
$$
                 \sum_{\substack{p\le X\\p\equiv1\bmod d}}1/p
             =\frac{Y+O(\log(2d))}{\varphi(d)}\qquad(1\le d\le X).
$$
For $d=1$ use the ordinary prime reciprocal estimate. Expanding $g(p)^{-s}$ with factors $1+(q^{-s}-1)\mathbf1_{q\mid p-1}$ involves only $d\mid Q$, and $Q\le X$ eventually. The total error is at most a constant times
$$
 \sum_{d\mid Q}\frac{\log(2d)}{\varphi(d)}
   =\prod_{q\le y}(1-1/q)^{-1}
             \left(\log 2+\sum_{q\le y}\frac{\log q}{q}\right)
   \ll(\log y)^2 .
$$
The main term divided by $Y$ is
$$
 \prod_{q\le y}\left(1-\frac{1-q^{-s}}{q-1}\right)
 =
 \prod_{q\le y}\frac{1-1/q}{1-q^{-1-s}}
 \prod_{q\le y}\left(1-\frac{(1-q^{-s})^2}{(q-1)^2}\right).
$$
The last product tends to one by summability and $s\to0$. By the classical [Mertens formulas (1)–(3)](https://arxiv.org/pdf/2306.09981#page=1) the numerator of the first product is asymptotic to $e^{-\gamma}/\log y$. The reciprocal denominator is asymptotic to $\zeta(1+s)\sim1/s$, since $\sum_{n>y} n^{-1-s}\ll y^{-s}/s=o(1)$. Now $\log y\sim Z$, proving (2).

## 2. Upper bound

Take $y=Y/Z$, and for $n=b-1$ put $B(n)=\sum_{p\mid n}\log g(p)$. Prime powers are taken only once in this sum. We have
$$
                       B(n)\le\log(n/\lambda(n))+\log Q.            \tag{4}
$$
Indeed $\lambda(n)$ divides the least common multiple of the $\varphi(p^j)$ for the exact prime powers in $n$. At each $q\mid Q$ the product of these latter integers contains at least one copy of $q$ for each $p$ with $q\mid p-1$. Passing to the least common multiple loses at least that number minus one. This proves (4).

A counted base has $\lambda(n)\ge M_b$ and $B(n)\le \kappa Y+o(Y)$ since $\log Q=O(y)$. Put $f(n)=e^{-sB(n)}$. The elementary bound
$$
           \sum_{n\le X}f(n)\ll \frac X{\log X}
                         \exp\left(\sum_{p\le X}\frac{f(p)}p\right)
$$
follows by discarding $n\le\sqrt X$ and summing $f(n)\log n$ on the rest. Split off each exact prime power in $\log n$, bound $\sum_{p^j\le z}j\log p\ll z$ by the prime number theorem, and sum the remaining $f(m)/m$ by the Euler product. The prime powers of exponent at least two add $O(1)$ to its logarithm since $0<f\le1$.

Thus by (2) the upper coefficient of $Y/\sqrt Z$ in $\log(E_{c,\kappa}(X)\log X/X)$ is at most $a\kappa+e^{-\gamma}/a+o(1)$. Take $a=e^{-\gamma/2}/\sqrt\kappa$.

## 3. Inputs concerning multiplicative orders

Write $i(p)=(p-1)/\operatorname{ord}_p(2)$ for odd primes $p$. The estimate we use is
$$
        \#\{p\le x:i(p)\ge h\}
              \ll \pi(x)/h+x\log\log x/(\log x)^2,
                      \qquad 1\le h\le\log x .                     \tag{5}
$$
This is [P. Kurlberg and C. Pomerance, Theorem 6, p. 986](https://msp.org/ant/2013/7-4/ant-v7-n4-p08-p.pdf#page=7) with $g=2$, whose perfect-power parameter is one. Their [footnote 1](https://msp.org/ant/2013/7-4/ant-v7-n4-p08-p.pdf#page=2) specifies the required Riemann hypotheses for Dedekind zeta functions. We use [OpenAI's theorem, family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md) with [A. V. Sutherland's independent checks](https://math.mit.edu/~drew/erh/). The cited formal work is an external input. We have not rebuilt it locally or formalized the application here.

In particular by partial summation
$$
          \sum_{\substack{p\text{ in }(3)\\ i(p)>y}}\frac1p=o(1)
                \qquad(y=YZ^4),
$$
since the two contributions are $O(Y/y)$ and $O((1+\log Y)/Y^4)$. In the rest of the lower bound use this larger $y$.

## 4. A family of small prime factors with prescribed total cost

Fix $0<\alpha<\kappa$ and take $a=e^{-\gamma/2}/\sqrt\alpha$. Choose a random subset of the primes in (3), including each $p$ independently with probability $w_p/(1+w_p)$, where $w_p=g(p)^{-s}/p$. For its product $r$ the law is
$$
      \mathbb P(r)=\frac{e^{-s B(r)}}{r\,H(a)},\qquad
      H(a)=\prod_{p\text{ in }(3)}(1+w_p),\qquad
      \log H(a)=\left(\frac{e^{-\gamma}}a+o(1)\right)Y/\sqrt Z .
$$
The last equality follows from (2). Then $B(r)/Y\to\alpha$ in probability. Indeed for any fixed $t<a$ the expectation of $\exp(tB(r)/\sqrt Z)$ is $H(a-t)/H(a)$. The limiting logarithm after division by $Y/\sqrt Z$ is $e^{-\gamma}((a-t)^{-1}-a^{-1})$, with derivative $\alpha$ at zero. The exponential Markov inequality with small fixed $t>0$ and $t<0$ proves the two tail bounds.

With probability tending to one, $r$ has at most $Y^2$ prime factors by the first moment, hence $r\le X^{1/Y}$. All its $i(p)$ are $\le y$ with probability tending to one by (5). We need two more estimates on $r$. Put
$$
 \begin{split}
   A(r)&=\sum_{p\mid r}\ \sum_{\substack{q\le y,\ j\ge2\\q^j\mid p-1}}\log q,\\
   C(r)&=\sum_{\substack{p<p'\\p,p'\mid r}}\
          \sum_{\substack{q>y,\ j\ge1\\q^j\mid\gcd(p-1,p'-1)}}\log q.
 \end{split}
$$
Both quantities are $o(Y)$ in probability.

For $A(r)$ each fixed $q^j$ contributes $o(Y)$ by (2). The remaining terms can be bounded using $w_p\le1/p$ and the uniform progression estimate in Section 1. After division by $Y$ this gives a summable majorant $O(\log q(1+j\log q)/\varphi(q^j))$ for $j\ge2$. Thus $\mathbb E A(r)=o(Y)$. For $C(r)$ use independence and the same progression bound to obtain
$$
  \mathbb E C(r)
      \ll\sum_{q>y}\sum_{j\ge1}
           \frac{\log q\,(Y+j\log q)^2}{\varphi(q^j)^2}
      \ll\frac{\log y\,(Y+\log y)^2}{y}=o(Y).
$$
The last inequality follows by including all integers greater than $y$ in place of primes and summing the geometric tails. This proves the assertions by Markov's inequality.

For all these products $r$, the part of every $p-1$ supported on primes $>y$ divides $\operatorname{ord}_p(2)$, since $i(p)\le y$. The logarithm of the multiplicity lost on taking the least common multiple of these large-prime parts is at most $C(r)$, by counting each shared prime power in pairs. Therefore
$$
             \log(r/\operatorname{ord}_r(2))
            \le B(r)+A(r)+C(r)+o(1).                              \tag{6}
$$
Here $\sum_{p\mid r}\log(p/(p-1))=o(1)$ by (3) and the number of prime factors.

## 5. Completing the products

For each such $r$ consider primes $P$ between $0.6 X/r$ and $0.9 X/r$. There are $\gg X/(r\log X)$ by the prime number theorem, uniformly since $r\le X^{1/Y}$. All but a vanishing proportion have $i(P)\le y$ by (5). With $P$ uniform among these primes before exclusions, the [Brun–Titchmarsh inequality, Lemma 2.3](https://hrj.episciences.org/8343/pdf#page=3) gives
$$
            \mathbb E_P\log\gcd(P-1,\varphi(r))
              \ll\sum_{q^j\mid\varphi(r)}\frac{\log q}{\varphi(q^j)}.
$$
Indeed all moduli on the right are at most $X^{1/Y}$. Terms with $q\le y$ give $O(\log y)$ by Mertens' first theorem. For $q>y$ use the union bound over the primes $p\mid r$: a prime power $q^j$ dividing the product $\varphi(r)$ might be assembled from several $p-1$, but the full sum at a given $q$ is already $O(\log q/q)$ if $q$ occurs at all. Its expectation over $r$ summed on $q>y$ is therefore
$$
          \ll\sum_{q>y}\frac{\log q}{q}
                     \frac{Y+\log q}{\varphi(q)}=o(Y).
$$
Thus outside a set of products of probability tending to zero the average completion cost is $o(Y)$, and a positive proportion of the completions have this cost $o(Y)$ as well. One may equivalently apply both Markov bounds with any fixed small multiple of $Y$.

Fix $\epsilon>0$ small compared with $\kappa-\alpha$. Retain products with $|B(r)-\alpha Y|\le\epsilon Y$ and the preceding good properties. For the specified completions, (6), the gcd bound and $\log i(P)\le\log y=o(Y)$ give
$$
       \log(rP/\operatorname{ord}_{rP}(2))
                              \le(\alpha+\epsilon)Y+o(Y).
$$
Hence $b=1+rP$ is counted in (1). There is no duplication, since $P$ is the unique large prime in the product. The retained products have probability $1-o(1)$, so their sum of reciprocals is at least
$$
                      (1-o(1))H(a)\exp(a(\alpha-\epsilon)Y/\sqrt Z).
$$
Multiplying by the completion count gives the lower coefficient $e^{-\gamma}/a+a(\alpha-\epsilon)$ in (1). First decrease $\epsilon$ and then take $\alpha$ up to $\kappa$. This proves (1). For $\lambda(b-1)$ the same argument simply uses the full $p-1$ and $P-1$ on squarefree odd products, so all uses of (5) can be omitted. $\square$

The [integer and rational checks](verify_long_labels.py) compare the valuation costs, factorization identities, and the finite subset measure. They do not make a numerical estimate of the little-oh term. The count (1) quantifies the reach of one sufficient condition. Even the lower bound in (1) gives no evidence for counterexamples.
