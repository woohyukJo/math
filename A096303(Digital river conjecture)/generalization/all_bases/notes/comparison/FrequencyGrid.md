# Bounding two frequency sums on a continuous range of slopes

**Status.** Analytic inequalities with a finite interval calculation. The parameters are the normalized separation of a lattice and a real slope. No base, orbit or phase is enumerated. The calculation uses nonnegative integer upper bounds in [C](frequency_grid.c) with [Python](verify_frequency_grid.py) handling the outer sums. Run `python -B verify_frequency_grid.py --jobs 14` from this directory, or choose a different worker count. It needs Python 3.10 or newer and a C11 compiler such as GCC or Clang.

Let $2^{30}\le b<2^{34}$, and let $m>1$ be the reduced odd denominator of any stable nonzero phase. Set $n_g=\operatorname{ord}_{m/g}(2)$ for $g\mid m$, using period one at denominator one. Put $B_g=b/n_g$ and $P=B_1$. For $K=192$ use
$$
 a(k)=\frac1{\pi k}\left(\frac{\sin(k/K)}{k/K}\right)^2,\quad
 Q_1(x)=(1-x^2)_+,\qquad Q_2(x)=\min(1,1/x^2),\quad Q_2(0)=1 .
$$

## 1. The bounds

For $1\le c\le4$, $|u|\le6$, $g=\gcd(k,m)$ in the summand, put
$$
 \mathcal A_i(c,u)=\frac1c\sum_{k\ge1}\frac{B_g a(k)}{\sqrt g}
     \sum_{v\in\mathbb Z\setminus\{0\}}
               Q_i\left(\frac{ku-vB_g}{c\sqrt k}\right).
$$
The table gives simultaneous upper bounds on $\mathcal A_1,\mathcal A_2$ when $P$ is at least the first entry.
$$
\begin{array}{r|rr|rr}
 &\multicolumn{2}{c|}{|u|/c\le5/4}&\multicolumn{2}{c}{|u|/c\le3/2}\\
 P_{\min}& A_1&A_2&A_1&A_2\\\hline
 1   &16.8&47.1&17.4&47.4\\
 32  &16.1&44.8&16.5&45.5\\
 64  &15.4&42.8&16.0&43.6\\
 128 &14.4&40.0&15.1&41.0\\
 256 &13.1&36.2&13.9&37.5\\
 512 &11.2&30.6&12.2&32.4
\end{array}                                                       \tag{1}
$$
We also use $\sum a(k)<1.94$ and $\sum\sqrt k\,a(k)<10$.

## 2. Removing the infinite tail

Let $N=4096$. For $k>N$ use the positive-axis majorant
$$
           \widetilde a(x)=\frac{(K/N)^2}{\pi x}\min(1,N^2/x^2).
$$
In the band estimate of [VariationAverage, Section 2](VariationAverage.md) apply its integral argument with this weight. The factor $x\widetilde a(x)$ is nonincreasing. After removing $(K/N)^2$ the integral of $\sqrt x$ times the weight is $8\sqrt N/(3\pi)$. At the endpoints use the larger weight $\min(1,N/x)/(\pi x)$ with the same factor restored. The number $r$ of distinct primes of $m$ is at most nine by the product of the first ten odd primes. Thus the band at radius $\beta\sqrt k$ is bounded by $A\beta+F|u|$, with $A$ as in (3) there and $F$ from the divisor sum at $6N$ in [TaperedAverage, Section 4](TaperedAverage.md), both including $(K/N)^2$. The two kernels are the averages of these bands at $\beta=ct$ and $\beta=c/t$ with measure $2t\,dt$ on $(0,1)$. After division by $c$ their tail costs are at most
$$
              2A/3+3F/2<0.34,\qquad 2A+3F/2<0.86 .                 \tag{2}
$$
Here the band proof allows all nonzero integer frequencies of time. The function `tail` uses the same Euler products and rounded sums for each $r$, and then takes maxima.

On $1\le k\le N$, bound $\sin(y)/y$ through degree $100$ at $y=k/K$ with absolute error $y^{102}/103!$ by the decreasing alternating tail. Square the bound on the magnitude and also use $\min(1,1/y^2)$. Round upwards in units of $2^{-40}$ to get $E_k$. For the two moments following (1) sum these bounds directly, rounding square roots down in denominators. Above $N$ the respective remainders are at most $K^2/(2\pi N^2)$ and $2K^2/(3\pi N^{3/2})$. For the lattice calculation use $F_j=\max_{j\le k\le N} E_k$. Throughout the computation use $3.14159$ as a lower bound for $\pi$.

## 3. Reducing all moduli to exponent vectors

Group the finite part by $g$. Write
$$
       k=gj,\qquad R=B_g/(gc),\qquad t=|u|/c .
$$
The contribution at $g$ is at most
$$
   \frac{R}{\sqrt g}\sum_{j\le N/g}\frac{F_{gj}}{\pi j}
     \sum_{v\ne0}Q_i\left(\sqrt{g/j}\,(jt-vR)\right),               \tag{3}
$$
with $j$ restricted by $\gcd(j,m/g)=1$. Retain the following part of the restriction. When $p=3$ or $5$ divides $m$ and does not divide $g$, omit multiples of $p$ in $j$.

Keep the presence or absence of $3,5$ in $m$, and replace all other primes in increasing order by the smallest available odd primes above five. Give each divisor the same exponent vector on these new primes. At fixed $t,R$ this decreases $g$ weakly, so the bound (3) only increases. The retained exclusions are unchanged. Denote the new divisor again by $g$. Include every vector with $g\le N$ and
$$
          \left(\prod_{p\ \text{selected}}p\right)
                       \frac{g}{\operatorname{rad}(g)}\le2^{34}.
$$
This includes every original vector under consideration, since the missing primes must occur at least once in the original modulus.

The actual $R$ is at least $2^z/4$ with $z=\max(0,r-1-\nu(g))$, where $\nu(g)$ counts distinct primes. This follows from the least common multiple of the even group sizes in TaperedAverage, (7), before replacing the divisor. If $g$ has no prime above five, the original divisor is unchanged. Then $B_g\ge P$ by divisibility of orders, so also use $z\ge\lfloor\log_2(P_{\min}/g)\rfloor$ by taking the larger lower exponent. These estimates allow an independent choice of $R,t$ at every divisor in (3).

For $R\ge7N/g$, the first kernel vanishes since $jt\le2R/7$ and $R-jt>\sqrt{j/g}$. For the second, using both signs, the inner sum is at most $5j/(gR^2)$ since $\zeta(2)(1+(7/5)^2)<5$. Thus $5/(7\pi g^{3/2})$ suffices for the whole contribution. Take the maximum with the bound on the remaining interval, separately at each divisor.

## 4. Continuous enclosure on the grid

Use denominator $D=4096$ in both variables in this section only. Starting at $d=D/4$, take intervals
$$
         d\le DR\le d',\qquad d'=\lceil49d/48\rceil ,
$$
continuing from $d'$ until reaching $\lfloor8DN/g\rfloor$. This covers the needed range through $7N/g$. For the lower exponent $z$ include each interval with $4d'\ge 2^z D$.

Within the interval replace $R$ by $d/D$ and simultaneously multiply $t$ by $d/(DR)$. This can only shrink the absolute distances in (3), with the new slope still in the allowed range. Bound the outside factor $R$ by $d'/D$. Cover the rescaled $Dt$ by all intervals $[a,a+8]$ up to the angular endpoint in (1). In the $j$ term use the distance of $vd$ to $[ja,j(a+8)]$ for every $v$. This bounds every real slope and every real spacing between grid endpoints.

Here are the integer summation rules in `frequency_grid.c`. Count all lattice points in this last closed interval, initially including zero. On either side the remaining distances are $x,x+d,\ldots$ with $0<x\le d$. For the $n$ distances $x_l$ through $D\sqrt{j/g}$, use the two kernel sums
$$
                 n-\frac{g}{jD^2}\sum_{l<n} x_l^2,\qquad n .
$$
The sum of squares is exact by the arithmetic progression formula. For the remaining second kernel use the first two inverse squares directly. If $y$ is the distance following them, use
$$
             \sum_{l\ge0}(y+ld)^{-2}
                    \le\int_{-1/2}^\infty (y+sd)^{-2}\,ds
                    =\frac{2}{d(2y-d)}
$$
by convexity, with multiplier $jD^2/g$. Round upwards in units of $2^{-20}$, then subtract a lower rounding of the $v=0$ term at distance $ja$. Multiply by the weights $F_{gj}/(\pi j)$ rounded up in units of $2^{-29}$. For each angular range retain the largest sum $H$ in these product units. After including $d'/D$ the output in units of $2^{-20}$ is
$$
                    \left\lceil
             \frac{\lceil H/2^{24}\rceil d'}{2^{17}}\right\rceil .
$$
Take maxima across spacing intervals, divide by $\sqrt g$ with a denominator rounded down, sum over exponent vectors and maximize over prime choices. This and (2) give (1).

## 5. Arithmetic range

All outer arithmetic is unbounded integer or rational arithmetic. The inner calculation uses unsigned integers of at least 64 bits. We detail the size checks before the cumulative test in the loop.

* The radius $M=D\sqrt{j/g}$ is at most $2^{18}/g$, $d\ge1024$ and $gd<2^{27}$. Thus $n\le257$. In the progression formula with $n>1$, $x,d\le M$ and all terms are nonnegative. The exact sum times $g$ is at most $njD^2<2^{45}$. The cubic count product fits even before division by six.
* In the tail $gy\le gM+3gd<2^{29}$, so $gy^2$ and $gd(2y-d)$ are below $2^{59}$. Also $gja\le2^{25}$ and the numerator $2jD^2\,2^{20}$ is at most $2^{57}$. The subtraction at zero cannot underflow by the directions of rounding.
* There are at most 33 interior lattice points. Each side costs at most $257+2+256$ plus three units of rounding in the kernel, since the integral remainder after scaling by $M^2$ is at most $M/d$. Each kernel before multiplication is below $1100\cdot2^{20}$ in integer units. The weight is at most $2^{29}+1$, so a new product is below $2^{61}$. Each partial sum is checked below $2^{59}$ immediately after addition. Thus no unchecked addition can overflow. Finally $d'<2^{28}$ so the product in the output formula is at most $2^{35}d'<2^{63}$.

The calculation has 739 divisor and exclusion pairs. Splitting their spacing ranges into 867 jobs only changes the order of taking maxima. $\square$
