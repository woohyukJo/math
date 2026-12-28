# Two explicit discrepancies for the first digit

Fix $2^{96}\le b<2^{128}$, $D=b-1$. Take any nonzero stable doubling cycle modulo $D$ and its fractions $x_i=\{u2^i/m\}$ in lowest terms. Put $\ell$ equal to its period. Let $\lambda=\min_z\operatorname{avg}\{z-x_i\}$, $\omega=\lambda+\Lambda$ as in [RelativeWidth](RelativeWidth.md), and let $g_i$ denote the first fast line coefficients on its minimal rotation orbits.

**Theorem.** For either choice of sign, every real $z$ and every consecutive interval $I$ of indices we have
$$
    \left|\sum_{i\in I}\{z\pm x_i\}
                   -|I|\operatorname{avg}\{z\pm x_i\}\right|< b\,2^{-32}.
                                                                    \tag{1}
$$
The average is over the full cycle. If $\ell>b\,2^{-24}$, then also
$$
           |\operatorname{avg}\{z\pm x_i\}-1/2|
                       <0.08\cdot2^{-10}.                          \tag{2}
$$
In particular $\omega>0.43$ under this period condition. On every cycle, with no length condition,
$$
                          g_i/b>\lambda-2^{-12}.                   \tag{3}
$$
The estimates include one-sided limits by using the strict slack in the proof. We use the exact normalization of the Fourier coefficients to keep the loss small.

## 1. Frequency weights

Put $a(d)=\sqrt d\prod_{q\mid d}(1-1/\sqrt q)$, with the product over primes and $a(1)=1$. Summation over divisors gives $\sum_{d\mid n}a(d)=\sqrt n$. In particular
$$
       \sum_{d\mid m}\frac{a(d)}d\le
                    \prod_{q\mid m}(1+1/\sqrt q)<10 b^{1/40}.       \tag{4}
$$
Indeed the geometric sum on all positive powers of $q$ is $1/\sqrt q$. At primes $q\ge256$, $1/\sqrt q<(\log q)/40$. On odd primes below 256 the [rational check](verify_frequency_weights.py) bounds the product of the positive losses after raising to the fortieth power and dividing by $q$, using $\lfloor2^{16}\sqrt q\rfloor/2^{16}$ for a lower square root.

For the function $\{z\pm i/m\}$ on the residue grid, the magnitude of the normalized Fourier coefficient at $0<k<m$ is exactly $1/(2m\sin(\pi k/m))$. Its first difference is constant apart from a single jump of size one. Taking $k_*=\min(k,m-k)$ gives the upper bound
$$
                   \frac1{2\pi k_*}+\frac{\pi k_*}{6m^2}.
$$
This uses $1/\sin x\le1/x+x/3$ for $0<x\le\pi/2$, by the cubic sine bound. The sum of these bounds weighted by $\sqrt{\gcd(k,m)}$ is at most
$$
                        \frac{2+\log b}{3}
                              \sum_{d\mid m}\frac{a(d)}d .           \tag{5}
$$
To verify it insert $\sum_{d\mid k_*,\,d\mid m} a(d)$. For $k_*=dj\le m/2$ the first contribution including both frequencies is at most $(1+\log b)/(\pi d)$ per $a(d)$. The second is at most $\pi/(24d)+\pi/(12m)\le\pi/(12d)$, since $d\le m/2$. This proves (5). For the normalized Fourier coefficients of a time interval on the period of length $\ell$, the bound at nonzero frequencies is twice the same one with $\ell$ in place of $m$. Their sum is at most $2(2+\log b)/3$.

## 2. The two estimates

Apply the complete sum bound of [MovingArgument, (3)](MovingArgument.md). Subtracting the full mean in (1) removes both constant frequencies after deletion of complete periods. By (4)–(5) the left side of (1) divided by $b$ is at most
$$
                    \frac{20}{9}(2+\log b)^2 b^{-19/40}<2^{-32}.
$$
For (2) use only the spatial expansion with its complete sums, and include a grid error at most $1/m$. The resulting bound is
$$
 \frac1\ell+\frac{10(2+\log b)b^{1/2+1/40}}{3\ell}
          <2^{24}\left(\frac1b+\frac{10(2+\log b)}{3b^{19/40}}\right)
          <0.08\cdot 2^{-10}.
$$
Both scalar bounds decrease from $2^{96}$ onwards. In particular the argument at the end of RelativeWidth applies, giving $\omega>0.43$.

## 3. The fast comparison

Repeat Section 2 of RelativeWidth with $T=\lfloor b/2^{16}\rfloor$ and $\mu_0=\lambda-2^{-13}$, positive by [BinaryWidth, (2)](BinaryWidth.md). The total variation of the lifts on a positive-reward path is at most $(5T+4)/D$ as there. In (1) use $T\ge b/2^{17}$, so the mean reward would be at most
$$
                      -2^{-13}+2^{-15}+6/2^{16}=0,
$$
with strict inequality by (1) and the strict bound on the variation. Thus the potential has range at most $\lceil T/2\rceil+1$. Its mass loss costs less than $2T$ in the coefficient as in RelativeWidth. This proves (3). $\square$
