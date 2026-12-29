# Covering initial phases by shifts of a two-digit clock

**Status.** A sufficient hand criterion for any $b\ge128$ and a finite implementation for a smaller test range. The [search](search_phase_cover.c) and the [replay](replay_phase_cover.c) are separate programs. The [driver](verify_phase_cover.py) handles the existing interval $128\le b\le256$. An optional second set is a timing sample. The sample does not certify the intervening bases. No Lean proof is claimed.

There are three tests in [DigitWitness](../comparison/DigitWitness.md). Each can cost $b^2$ steps per initial phase. We transfer a single successful witness to several rotations by charging the digit sum of a clock shift. A budget of $K$ then allows $(K+1)(K+2)/2$ possible shifts, before coincidences on the cycle. The lower and upper tests can use different budgets. To save work in finding certificates, the admissible weight interval of [RadixBand](RadixBand.md) can also be inverted before any of these three tests are run.

## 1. Setting and phase sets

Let $D=b-1$, $B=b^2$, $s=s_b$, $F(v)=v+s(v)$. Fix a nonzero stable cycle $d_i$ of length $\ell$ modulo $D$ with $0<d_i<D$, $d_{i+1}=2d_i-D\epsilon_i$, $\epsilon_i\in\{0,1\}$. Indices are cyclic. Let $c_i$ be the exact finite-peak thresholds on its rotation orbits, with the conventions of [ExactFloor](../comparison/ExactFloor.md).

For $0\le K\le b/16$ put
$$
  S_K=\{jb+r:j,r\ge0,\ j+r\le K\}.
$$
Each $h=jb+r\in S_K$ satisfies $s(h)=j+r$, $h-s(h)=Dj$ and $h\le Kb$. Write $\delta_h=K-s(h)$. In particular $h+\delta_h=K+Dj\le Kb$. Use two lists of tested phases $P_-,P_+\subseteq\mathbb Z/\ell\mathbb Z$ with
$$
   P_-+S_{K_-}=\mathbb Z/\ell\mathbb Z,\qquad
   P_+-S_{K_+}=\mathbb Z/\ell\mathbb Z .                            \tag{1}
$$
For each target phase we only need one representation of each kind. Such covers exist by taking all phases. The arithmetic saving comes from using smaller lists whenever possible. For example if $\ell$ divides $b$, the first digit alone gives all the distinct residues of $S_K$. If all the shifts are distinct, each translate covers the full triangular count. The algorithm checks the actual unions in (1).

**Theorem.** Let $c\le C$ be integers with $2(c-1)\ge-b$, $c-1+K_-\le0$ and $-b/4\le C-1\le b/3-1$. If the lower test of Section 2 and the two upper tests of Sections 3–4 pass on the indicated lists, then
$$
                  c\le \min_i c_i\le\max_i c_i\le C
$$
and the common early exit condition of [WeightedBridge, Section 1](WeightedBridge.md) holds at $C$. The assertions about the lower and upper bounds can be used independently.

In both directions we use monotonicity of $F$ on each residue progression modulo $D$ below $b^3$. For $v,v+D$ in this range the addition makes at most two carries. Thus $F(v+D)-F(v)$ is $2D$ minus at most $2D$. We will use the consequence
$$
       v\equiv w+\delta\pmod D,\quad
       0\le v\le w+\delta<b^3,\quad w,\delta\ge0
          \ \Longrightarrow\ F(v)\le F(w+\delta)\le F(w)+2\delta. \tag{2}
$$
The last inequality is subadditivity of the digit sum and $s(\delta)\le\delta$.

## 2. Moving the lower test forward in clock time

Set $K=K_-$, $H=25D$, $V=28D$, $a=c-1$, $a_s=a+K$. For each $p\in P_-$ start with $x=V$. For $i=0,\ldots,B-1$ set the restart level to $V$ at $i\le Kb$ and $H$ afterwards. Take the largest nonnegative $w$ bounded by the larger of $x$ and the restart level, with
$$
                     w-i+a_s-1\equiv d_{p+i}\pmod D .
$$
Require $w+K<b^3$, update $x=F(w)+a_s-s(i)$ and require $x+K<b^3$. The last output must satisfy $x+K\le H$.

**Proof of the lower bound.** Fix a target phase $p+h$ as in (1), write $\delta=\delta_h$, and use the unmodified short test of DigitWitness at coefficient $a$. Compare its input $v$ at $t$ with the sampled input $w$ at $t+h$. At $t=0$ the sampled restart is $V$. Since the shift in the phase equations is
$$
                       h+a-a_s\equiv-\delta\pmod D ,
$$
we have $v\equiv w+\delta\pmod D$. The largest admissible input convention gives $v\le w+\delta$. In detail, if $v-\delta<0$ the bound holds directly, and otherwise $v-\delta$ is an available sample input at its ceiling. By (2) and $s(t+h)\le s(t)+K-\delta$,
$$
           F(v)+a-s(t)\le F(w)+a_s-s(t+h)+\delta .
$$
At the next inputs the ceilings preserve this comparison, including all restarts. Thus the target peak is below $b^3$ and after $B-h$ steps its bound is at most $H$.

For the remaining $h$ steps the clock has high digit at least $b-K$. At a low digit $u$, while $v\le H+351<28b$, the increase is at most
$$
       27+D+a-(b-K)-u\le26-u .
$$
The sum of the positive parts in one row is $26\cdot27/2=351$. Every suffix of a whole row has nonpositive sum because $b\ge128$. On an initial partial row ending at the last digit the same statements hold. Since the restart is to at most $H$, induction on the rows gives peak at most $H+351$ there and final value at most $H$. The original short test now holds on every phase. DigitWitness, Section 5, gives $c_i\ge c$ on all the orbits. $\square$

## 3. A forward witness closed on one block

Use $K=K_+$, choose a common integer $2\le N\le16b$, and put $a=C-1$, $a_s=a-K$. We require an additional condition if $K>0$. Write $N=Rb-k$ with $R=\lceil N/b\rceil$, so $1\le R\le16$. Require
$$
                \lceil b/2\rceil+K-C+3\le k\le b-R-K-2.             \tag{3}
$$
For $K=0$ this condition is omitted.

At each $p\in P_+$ take $n_0=N$. For $0\le i<B$ put $u=i\bmod b$ and $v_i=i+1-a_s+d_{p+i}-Dn_i$. We require
$$
\begin{split}
       -16B+Kb&\le v_i-i\le B-22b,\qquad v_i<B,\\
 n_{i+1}&\ge n_i-\epsilon_{p+i}
       +\left\lfloor\frac{u+1-a_s+d_{p+i}+n_i}{b}\right\rfloor
       +\left\lfloor\frac{v_i}{B}\right\rfloor .                  \tag{4}
\end{split}
$$
The closing tests are
$$
               n_i+\lfloor(B-i)/b\rfloor\le N
                               \qquad(B-Kb\le i\le B).             \tag{5}
$$
In particular there is no spatial strip condition at the output $i=B$.

**Proof of the transfer.** At phase $p-h$ use $h=jb+r\in S_K$ and $\delta=K-j-r$. In the target block at $a$ take
$$
   n_t^*=\begin{cases}
               N&0\le t<h,\\
               n_{t-h}+j&h\le t<B,\\
               N&t=B .
          \end{cases}
$$
On the prefix, which is empty when $K=0$, the signed height is
$$
         v_t^*=-RB+(R+k)b-k+t+2-C+d_{p-h+t}.
$$
For $0\le t<h$ we have $\lfloor v_t^*/B\rfloor=-R$. Indeed the remainder displayed after $-RB$ is nonnegative and below $B$ by (3) and $h\le Kb$. The spatial bounds $-16B\le v_t^*-t\le B-22b$ and $v_t^*<B$ follow as well. With $u=t\bmod b$ the first floor on the right of (4) for this target equals
$$
                R+\lfloor (u+2-C+d_{p-h+t}-k)/b\rfloor
                              \le R+\epsilon_{p-h+t}.
$$
Use $u\le D$ and the lower bound in (3), splitting at $d=D/2$. Hence the constant count $N$ is admissible along the prefix. At $t=h$ the count may increase by $j$.

Thereafter let $i=t-h$. The target height is $v_i-\delta$, with
$$
          v_t^*-t=v_i-i-h-\delta\ge -16B
$$
because $h+\delta\le Kb$. Both upper limits are inherited. In the first floor the increase of the low clock digit is at most $r$, the count increases by $j$, and the coefficient increases by $K$. Thus this floor cannot increase. The second floor cannot increase either. This proves the target update inequality, with the last step closed by (5) at $i=B-h$. The argument includes $h=0$.

Every incoming phase now has a length-$B$ witness beginning and ending with count $N$. Concatenate them in the order forced by the phase at each block origin. After $\ell/\gcd(\ell,B)$ blocks the phase and count have returned. This gives the period condition of DigitWitness with initial lag
$$
                   \lambda(d)=DN+C-2-d.                            \tag{6}
$$

**Allowing a larger lag.** For clarity, in the argument of DigitWitness the lower bound $-9B$ on $v_i-i$ can be replaced by $-16B$. This change affects the attachment time, which is allowed to depend on the base. In Section 3 there the case $t\ge Y$ at a possible loss of tracking gives $t-Y\le16B<b^3$. Thus $s(t-Y)\le3D$, and $x'\ge Y-4b$ is unchanged. If $t<Y$ it is the unchanged *upper* bound on the witness and inequality (5) of that note that give $Y-t\le D\nu_b(Y)$. All its recovery estimates stay the same. Use $19B$ instead of $12B$ for the initial interval, so the attached height past that clock is at least $t-17B$ when outside recovery. The large-height clause uses the same change to the bounded initial clocks. The common test uses $I=19B+1$. The terminal ceiling in Section 4 below uses the actual new lag (6). This proves the upper conclusion on $c_i$ from (4)–(5) and leaves the terminal condition for common early exit.

## 4. A reverse test on the same list

Choose $1\le m\le b-17$, put $J=mB$ and keep $K,N$ from Section 3. At each $p\in P_+$ start at
$$
                  w_0=J+B+DN+C-K-3-d_p.
$$
Use the consecutive clocks $j=J-1,J-2,\ldots,Kb$. At each input require $w\ge0$, $w+K<b^3$, then put
$$
                         w'=F(w)-(C-K)-s(j).
$$
Require a first negative output by the end of this test and at that output either
$$
                  w'+K<0,\qquad\text{or}\qquad
                  j>Kb\ \text{ and }\ C+s(j-1)\ge3K .             \tag{7}
$$

**Proof.** Fix the same target phase $p-h$ from Section 3. At clock $J-1$ its largest initial deficit in DigitWitness, (4), is $J+B+DN+C-3-d_{p-h}$, since this value already has the required residue. We show that after $t$ reverse steps, $0\le t\le h$, the deficit, if still present, is bounded by
$$
                 V_t=J+B+DN+C-3-s(t)-d_{p-h+t} .
$$
Its residue is that of $V_t$ at every step. The initial equality is just the given cap. If $h>0$, set
$$
             L_t=k+C-3-s(t)-d_{p-h+t}.
$$
For $t\le h$ use $s(t)\le K+D$ and (3). Then
$$
    V_t=(m+R)B+(b-R-k)b+L_t,\qquad
          -2\le\lfloor L_t/b\rfloor\le1 .
$$
The middle digit adjusted by $\lfloor L_t/b\rfloor$ is between zero and $D$, and $m+R\le D$. Thus $0\le V_t<b^3$. If $\epsilon_{p-h+t}=0$ then $L_t\ge-b$ by $d_{p-h+t}\le D/2$. At $t<h$ use $s(J-1-t)=m-1+2D-s(t)$ and $s(t+1)-s(t)=1-D\nu_b(t+1)$. Expansion of the three digits gives
$$
 F(V_t)-C-s(J-1-t)-V_{t+1}
  =-D\big(1+\lfloor L_t/b\rfloor+\nu_b(t+1)+\epsilon_{p-h+t}\big)
  \le0 .
$$
The desired bound now follows by monotonicity on a progression. For $h=0$ the bound at the sole initial time follows directly from the sampled cap plus $\delta$.

In all cases $V_h=w_0+\delta$ for $\delta=K-s(h)$. During the sampled test at clock $j$ the target clock is $j-h$. If $v$ is its current deficit then $v\equiv w+\delta\bmod D$. From $v\le w+\delta$, (2) and $s(j)\le s(j-h)+K-\delta$ we obtain
$$
                  F(v)-C-s(j-h)\le w'+\delta .
$$
At the first negative sample output the target has either stopped or remains at most $K-1$. In the latter case the second alternative of (7) guarantees one more input with $C+s(j-1-h)\ge2K$, while $F(v)\le2K-2$. This forces a negative output as well. All input heights have stayed below $b^3$, which proves the original terminal comparison at every phase. Section 4 of DigitWitness, with the lag modification in Section 3 above, proves the common early exit. $\square$

## 5. Choosing the certified coefficients

Use $g_-$, $L$ and the required failure length $n$ of RadixBand, Section 4. Here $L$ is the largest phase representative below $D/2$ and $n$ is unrelated to the counts $n_i$ in (4). For fixed $C$ take the same permitted rational weight $z$ as in [the original driver](verify_radix_band.py) at $p=g_--C$. Use only $p\ge6$. With $d=C-c$ the two variable tests of RadixBand, (3), reduce to
$$
            2d+n+5\le b,\qquad
              z^{-d}(z^{-n-1}+z^b)<1+z^2 .
$$
In particular a real estimate for the strict upper endpoint for $d$ is
$$
      \frac{\log(1+z^2)-\log(1+z^{b+n+1})}{-\log z}-n-1 .
$$
The lower limit on $c$ in this search is the maximum of $L+3-\lfloor3b/5\rfloor$, $\lceil b/2\rceil+10-b$, and $1-\lfloor b/2\rfloor$. They ensure the fast upper ceiling, the left entrance and the lower coefficient range. The driver checks the weight and both inequalities by rational powers for each accepted $c$. If $c-1$ is in the domain it checks that this neighbor fails. Since both tests are monotone in $d$ for fixed $z$, the chosen $c$ is the least admissible integer **for this $C$, weight and domain**. It is a certified lower bound on $\min_i c_i$ and need not be its value.

The program uses a short list of proposed costs, including $C=\max(2,\lceil b/50\rceil-6)+K_+$ with $K_+\le b/130$. It can also use a one-phase lower test to suggest a cost. These heuristics were tuned on the timing sample. All certificates are checked at their actual inputs. No monotonicity of success of these searches and no inference from search failure are needed.

A deterministic cover chooses the translate with the most currently uncovered phases, breaking ties by the smallest index. Write $s=|S_K\bmod\ell|$. At least $s/\ell$ of the remaining phases are covered at each step by averaging over translates. Thus $1+\lceil(\ell/s)\log\ell\rceil$ tests suffice for a nonempty cycle, and one is enough if $s=\ell$. Taking only $j=0$ also gives a direct cover of size $\lceil\ell/(K+1)\rceil$ for $K<\ell$. The implementation tests the finite cover explicitly. At fixed $m$, replay of the three comparisons takes at most
$$
                    (|P_-|+(1+m)|P_+|)b^2
$$
updates. Finding a suitable budget and paying for any fallback are additional tasks. There is no assertion that a budget proportional to $b$ is always available.

## 6. Reproduction

Run the following from this directory, using Python 3.10 or later and a C99 compiler. Up to twelve workers are supported. On Windows the script can use the bundled Clang compiler in the existing toolchain without invoking Lean.

~~~text
python -B verify_phase_cover.py --jobs 12 --all-phases
python -B verify_phase_cover.py --jobs 12 --samples --all-phases
~~~

The default inventory is the original interval $128\le b\le256$. The sample flag selects only the fixed list of 34 performance samples from 318 to 1021 in the driver. No lower or upper digit coefficients are read from previous runs. Each run rebuilds the ordered and inverse tests in a temporary directory with a restricted input inventory. The driver checks the phase cycles and the rational windows. The C search proposes the integers $(c,C,N,m,K_-,K_+)$. The separate replay uses (4), checks the signed digit identity and verifies both covers in (1). The optional last pass sets both budgets to zero and checks the target recurrences **directly on all phases** at the same $(c,C,N,m)$.

The permitted integer sizes are deliberately restricted. For $b\le1024$ the cube fits in signed 32 bits. In the signed search the sampled height is in $[-16B,B)$ at the digit calculation. Its digit sum is obtained by adding $16B$ and subtracting 16 from the resulting high digit. For $0\le x<b^3$, the search computes $\lfloor x/B\rfloor$ by a ceiling reciprocal at scale $2^{52}$. Its error before taking the floor is less than $1/B$ since $b^5<2^{52}$, and the product is below $(b+1)2^{52}$. Replay uses ordinary integer division. In the temporary phase test the inverse height up to $80b$ steps is bounded by $2b+320b^2$, since each increase is below $4b$. The ordered test retains its 64-bit products. Its integer power table has entries bounded by $10^6 (b/D)^{8b}<4\cdot10^9$ and its largest such multiplication uses a factor at most 1024. The initial and final costs of the scalar tests are computed in Python.

**Observed results.** On one 12-worker run the default test passed 709 of 742 labels directly. For 33 it requested the original search on those labels only. The resulting joint test again passed the entire interval, including the 12 labels requiring the separate arguments of [FullBand](FullBand.md). The sample run passed all 297 labels in these individual measurements. These are finite verification results. The uses of the comparison at unbounded orders and the reduction to physical paths are hand arguments.

| Inventory of accepted certificates | Tested lower phases | Tested upper phases | All phases per test | Sparse steps | Full steps |
|---|---:|---:|---:|---:|---:|
| 709 labels in the known band | 10,571 | 8,032 | 14,641 | 1,098,935,107 | 1,868,845,394 |
| 297 timing labels | 2,722 | 2,067 | 8,772 | 1,815,248,543 | 7,042,070,553 |

The counts include the reverse test through its actual stopping step. In the same run the sparse and full replay times were 1.08 and 1.69 seconds on the band, and 2.07 and 7.80 seconds on the timing sample. With the ordered and inverse calculations, the two-digit search and sparse replay, the scalar checks and any fallback, elapsed times were 14.02 and 16.58 seconds, respectively. Compilation and optional full replay are excluded from those totals. Timing depends on the machine and load. The sample used to set the heuristic does not determine the rate on other bases or guarantee the absence of exceptions.

## 7. Size of an exhaustive pass

Let $o(b)$ be the odd part of $b-1$. A single two-digit pass at **each phase** over the range $128\le b\le T$ costs
$$
                H(T)=\sum_{b=128}^T b^2(o(b)-1)
                         = T^4/6+O(T^3\log T)
$$
updates. Indeed the nonzero phases are the $o(b)-1$ stable nonzero residues. Put $b-1=2^j n$ with $n$ odd. The leading sum for this $j$ is $4^j\sum_{n\le(T-1)/2^j,\ n\ {\rm odd}}n^3$, hence $T^4/(8\cdot4^j)+O(T^3/2^j)$. Sum the geometric series and account for the lower order terms.

| $T$ | $H(T)$ |
|---:|---:|
| 256 | 674,664,896 |
| 512 | 11,424,606,784 |
| 1,024 | 183,325,394,240 |
| 2,048 | 2,932,929,630,016 |
| 4,096 | 46,920,032,799,552 |

This is a reference count for one pass. It excludes the cost of choosing coefficients, the ordered potential, the reverse phase test and exceptional cases. The time saved by (1) depends on which budgets can be certified and on coincidences of the available shifts. The table can be regenerated without running the certificates, using the driver's `--counts` option.
