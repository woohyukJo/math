# An explicit fast lower bound with leading constant one

**Status.** Hand proof on every nonzero stable doubling cycle. The table used in [OrderedCharge](OrderedCharge.md) can be constructed abstractly from short binary blocks. No enumeration of bases, estimate for exponential sums, or phase equidistribution is needed.

Let $b\ge4$, $D=b-1$, $R=\max(12,\lceil\log_2 D\rceil)$. In the ordinary exact comparison
$$
  x(t+1)=x(t)+s_b(x(t))+a-s_b(t),\qquad
                      x(t)-t+a-1\equiv d_t\bmod D,
$$
let $d_t$ run over any nonzero stable doubling cycle. For $b\ge11$ use $g_i$ for the first exact speed-$b$ coefficient on any one of its minimal rotation orbits.

**Theorem.** For every $b\ge11$ and every such orbit,
$$
                       \boxed{\qquad g_i>b/R-26 .\qquad}            \tag{1}
$$
More generally $a>b/R-26$ is necessary in every $b\ge4$ for a nonnegative portion of the exact rule to go from $o(P)$ to $bP-o(P)$ within $P$ consecutive clocks along unbounded powers $P=b^h$. At $b\le312$ this follows from the unrestricted bound $a\ge1$ of [SharpLines](SharpLines.md).

## 1. A graph on a moving translate

Take $b>312$. The local inequality (4) of [BinaryWidth](BinaryWidth.md) holds with the enlarged $R$ above, since the argument there only needs a strict bound on constant runs. Use
$$
   \lambda_0=1/R-2^{1-R},\qquad
          \mu=\lambda_0-13/D,\qquad p=b\mu .
$$
Thus $0<\mu\le1/12$. At state $(d,w)$ with $0\le w<b$ and $\alpha=d/D$, allow **every** integer jump $J\equiv1+d\bmod D$. Put $w+J=bl+v$, $0\le v<b$. The following state is $(2d\bmod D,v)$. Assign reward
$$
                   G=J/b-\exp((J-w-p)/b).
$$
With $u=1-w/b$, $u'=1-v/b$ we have
$$
                  G+\tfrac38(u-u')\le\mu-|l-1|/4 .                 \tag{2}
$$
For the proof, the left side is
$$
                  l+\tfrac{11}8(u-u')-
                           \exp(l-1+2u-u'-\mu).
$$
Keeping the difference fixed, the maximum is obtained with $u'=0$ or $u=0$. If $l\le0$ use $u'=0$ and optimize over $u\ge0$, obtaining
$$
                 \tfrac5{16}l+\tfrac{11}{16}
                                      \big(\mu+\log(11/16)\big).
$$
On the other half-line the maximum is at zero. This proves (2) since $\log(16/11)>4/11$. If $l\ge2$, use $u=0$ and optimize over $u'\ge0$. The upper bound is
$$
                -\tfrac38 l+\tfrac{11}8\big(\mu+\log(11/8)\big).
$$
This gives (2) already at $l=2$ by $\log(11/8)<0.32$, and the slope is smaller thereafter. The other half-line has maximum at zero. For $l=1$ both maxima are at zero and $1-\exp(-\mu)\le\mu$. This proves (2). We also have $G\le w/b+\mu-1\le\mu$ by the tangent inequality for the exponential.

## 2. The effect of the phase order

Partition the phase sequence into the blocks of [BinaryWidth, Section 3](BinaryWidth.md), and use a whole block of length $n\le2R$. We claim that on every path in the graph,
$$
                              \sum G_i\le\alpha_n-\alpha_0 .        \tag{3}
$$
Here $\alpha_i$ denotes the consecutive phase fractions in this block. The assertion is immediate if the sum is below $-1$. Otherwise (2) gives
$$
              \sum |l_i-1|\le4(1+2R\mu+3/8)\le13.5 .
$$
The sum is integral, hence at most 13. The translates $z_i=\alpha_i-w_i/D\bmod1$ obey the exact relation
$$
                     z_{i+1}-z_i\equiv(l_i-1)/D\pmod1 .
$$
This follows from $w_{i+1}\equiv w_i+1+d_i-l_i\bmod D$. Lift them to real numbers with the indicated successive differences. Their span is at most $13/D$.

At the largest such lift $z$ use (4) of BinaryWidth. A fractional part increases by at most the increase of its argument, so
$$
           1-w_i/b\ge \{z_i-\alpha_i\}
                       \ge \{z-\alpha_i\}-13/D .
$$
The inequality includes $w_i=0,D$ at their actual integer values. Summing the tangent bound on $G_i$ gives (3) by the definition of $\mu$.

On an arbitrary finite path the complete blocks telescope to at most one in total. The two incomplete ends contribute at most $4R\mu\le4$. The same bound holds when no complete block is present. Thus from any state the supremum $\Phi$ of the total reward over finite paths, including the empty one, lies in $[0,5]$. By prepending a single step,
$$
                         \Phi(d,w)\ge G+\Phi(2d\bmod D,v).
$$
Consequently $H(d,w)=w/b+\Phi(d,w)$ has range in $[0,6]$ and
$$
                 l+H(2d\bmod D,v)-H(d,w)
                                   \le\exp((J-w-p)/b).              \tag{4}
$$
This constructs a table for all jumps without any hypothesis on the number of predecessors of a state.

## 3. From the potential to passage

Use the proof of OrderedCharge, Sections 2–3, with weight $r=\exp(-1/b)$, real parameter $p$, $M=6$, $T=5$, $A=10$. For this weight $r^{-b}=\exp(1)$ and (4) is exactly the required inequality. Its mass loss estimate remains strict with
$$
                              E=10/b+44/b^2 ,
$$
since $1-r<1/b$ and $L_r-1>b/2$. Thus passage requires $1-E<r^{p-a}$ and
$$
                        a>p+b\log(1-E)>p-10.6 .
$$
Indeed $bE/(1-E)<10.6$ for $b>312$. With a nonzero stable cycle $b\le2^R$, so $b\,2^{1-R}\le2$ and $13b/D<13.05$. These inequalities prove (1) in the remaining range. [SupportedRecords](SupportedRecords.md) supplies the necessary passages at $g_i$.

The gain over the direct jump estimate is in the leading coefficient. In particular
$$
                    \liminf_{b\to\infty}\ \inf_i
                         \frac{g_i\log_2 b}{b}\ge1
$$
over nonzero stable cycles and their orbits. The argument has no implication by itself for the upper estimate on the first unit coefficient, or the existence of a common early list.
