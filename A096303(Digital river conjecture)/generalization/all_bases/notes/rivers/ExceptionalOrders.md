# Counting the arithmetic exclusions in the phase test

Let $D=b-1=2^\alpha m$ with $m$ odd. For a period $\ell$ of doubling modulo $m$, let $g$ be its largest divisor supported on primes dividing $b$. Put $L=\log b$ and $\delta=(\log L/L)^{1/3}$. All logarithms here are natural.

**Proposition.** Outside a set of bases of counting function at most
$$
       \boxed{\quad X\exp\left(-(\log 2-o(1))
                               \frac{\log X}{\log\log X}\right),\quad} \tag{1}
$$
both inequalities
$$
             P^+(D)>2000/\delta,\qquad g\le b/(100 L)
$$
hold simultaneously for **all** periods in the base. The same bound holds with any other fixed positive constants in place of $2000$ and $100$.

Consequently, outside this set, a counterexample at even one drift would require a label on which every tag at its first exact unit coefficient is an early hit and every phase admits arbitrarily large unsuccessful launches, by [PhaseRectangles](PhaseRectangles.md). Indeed [CoefficientSweep](CoefficientSweep.md) handles the shorter labels at all sufficiently large bases. The count (1) concerns only the additional arithmetic exclusions in that test. It is **not** an unconditional bound for bases with a counterexample. For the number of bases having long periods themselves, see [LongLabels](LongLabels.md).

## Proof

We can use $\sqrt X<b\le X$. Write $R=\log X$, $S=\log R$. The condition $P^+(D)\le 2000/\delta$ allows only $O(R^{1/3})$ possible primes, each with exponent at most $R/\log 2$. This gives $\exp(O(R^{1/3} S))=X^{o(1)}$ choices.

Suppose $g>b/(100L)$ for at least one period. Let $p$ be the largest odd prime dividing $m$, and $t$ the number of distinct odd primes dividing $m$. There is such a prime for large $b$. Since $\ell$ divides the exponent of the units modulo $m$, it divides the least common multiple of the $\varphi(l^a)$ for the prime powers exactly dividing $m$. In this least common multiple at least $t-1$ factors of two are lost compared with the product. Therefore
$$
             2^{t-1}\le\varphi(m)/\ell\le100L,\qquad
                    t\le\frac{\log L}{\log 2}+O(1).
$$
Moreover $(g,m)=1$. Removing all prime powers of $m$ contributed by the factors $l^{a-1}$ gives
$$
                 g\mid B=\prod_{l\mid m,\ l\ {\rm prime}}(l-1),
                      \qquad B/g\le100L .
$$
Since $p^t\ge B\ge g$, this shows uniformly on our range of bases that
$$
                     p\ge b^{(\log 2-o(1))/S}.                     \tag{2}
$$

Write $b=Mp+1$. There is a factorization
$$
                p-1=a r,\qquad 1\le a\le100R,\qquad
                    \operatorname{rad}(r)\mid M+1 ,                 \tag{3}
$$
where $\operatorname{rad}$ denotes the product of the distinct prime factors. Indeed use $r=\gcd(p-1,g)$. Then $a$ divides $B/g$ and every prime of $r$ divides $b$ as well as $p-1$, so divides $b-M(p-1)=M+1$.

By (2) we have $M\le X^{1-(\log 2-o(1))/S}$, and at each fixed $M$, (3) leaves few candidates. Take $\eta=1/\sqrt S$. For $Y\ge1$,
$$
 \#\{r\le Y:\operatorname{rad}(r)\mid M+1\}
       \le Y^\eta\prod_{l\mid M+1,\ l\ {\rm prime}}(1-l^{-\eta})^{-1}
       \le Y^\eta\exp(o(R/S)) .                                    \tag{4}
$$
To verify the uniform error, the logarithm of the product is at most
$$
 \frac{1}{1-2^{-\eta}}\sum_{l\mid M+1,\ l\ {\rm prime}}l^{-\eta}
       \ll\sqrt S\sum_{2\le j\le 3R} j^{-\eta}
       \ll\sqrt S\, R^{1-\eta}=o(R/S).
$$
There are fewer than $3R-1$ distinct primes, and $R^{-\eta}=\exp(-\sqrt S)$.

Sum (4) with $Y=X/M$ over $a\le100R$ and $M\le Z=X^{1-(\log 2-o(1))/S}$. Each triple fixes $p$ and $b$. The total is at most
$$
   \exp(o(R/S)) X^\eta \sum_{M\le Z}M^{-\eta}
      \ll\exp(o(R/S)) X^\eta Z^{1-\eta},
$$
which is (1). Repeated counts across labels are harmless since (3) is necessary for the base itself. $\square$

The [integer checks](verify_phase_rectangles.py) include the divisibilities leading to (2)–(3). The estimate uses no hypothesis about how often two is a primitive root.
