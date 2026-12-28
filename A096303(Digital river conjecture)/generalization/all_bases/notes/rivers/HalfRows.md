# Meeting intervals wider than half the row spacing

**Status.** Hand proof candidate, with a finite certificate for elementary inequalities and phase strings at the short end of the base range. No distribution assumption on doubling cycles is used. Neither the number of rows nor the exponent of a spatial cell is bounded in the theorem.

Let $b\ge128$, $D=b-1=2^\alpha m$, $m$ odd, $s=s_b$ and $T_d(x)=x+s(x)+d$. A nonzero label is a nonzero doubling cycle of $x+d\bmod m$. For $m=1$ the assertion on nonzero labels is empty.

**Theorem.** There are integers $A,N$ depending only on the base, with
$$
    1\le N<b,\qquad A=\lfloor b/2\rfloor+2+N ,
$$
and a constant $\epsilon_b>0$ such that the following holds. For every sufficiently large power $P=b^h$ use
$$
 Q=P/b,\qquad d=P-Dh-A,\qquad M=N(Q+1)+1 .
$$
Simultaneously for all pairs of nonnegative integers $(i,x)$ with
$$
       0\le i\le\epsilon_b P,\qquad
       -(\lfloor b/2\rfloor+1)Q\le x-iP\le\epsilon_b P,\qquad
                           x+d\ne0\bmod m,
$$
we have
$$
       \boxed{\quad T_d^{\,M-i}(x)=T_d^{\,M-i'}(x')
           \quad\Longleftrightarrow\quad
                  2^{-i}(x+d)\equiv2^{-i'}(x'+d)\pmod m .\quad}      \tag{1}
$$
For $128\le b<4096$ one can use $N\le21$. For $b\ge4096$ we give explicit formulas with $N=O(\log b)$ in Section 4. They give a larger left interval of width
$$
            \left(\frac12+\frac{0.431}{\lceil\log_2(b-1)\rceil}
                           -O\left(\frac{\log b}{b}\right)\right)P .
$$
On a particular label with a better lower bound for the first speed-$b$ coefficient $g$, the same construction gives width $(1/2+g/b-O((\log b)/b))P$.

One drift works for all the nonzero labels. At a fixed external drift $e\ge0$ take a prefix of digit sum $d-e$ with a suffix block large enough to contain all these steps. This realizes the same identifications after translation. The theorem still leaves a gap between the tested intervals and distinguishes the corrected phases. It is a result about a part of the entrance problem for the generalized digital river criterion.

The proof combines three ingredients. First, an inequality at slope $b$ controls both the time to a hold and the motion after resetting. Second, [ZeroLeadRows](ZeroLeadRows.md) allows coefficients only slightly above $b/2$ even when one cell has several records for a tag. Third, the finite certificate can retain the last digit of the state in a bound for the necessary coefficient. This improves on treating the costs at individual updates independently.

## 1. Weights at slope $b$

Let $G$ be any integer from two to $\lfloor b/2\rfloor+3$ bounding the first speed-$b$ coefficient from below on the orbits under study. Lower values of $G$ than the actual coefficients are allowed. We may truncate a stronger lower bound at $\lfloor b/2\rfloor+3$. The bound $g\le\lceil b/2\rceil+8$ of [FastLines](../comparison/FastLines.md) already makes this truncation harmless in the width formula.

For $0<r<1$ put $L_r=\sum_{j=0}^D r^j$ and use the cumulative mass $V_r$ with digit weights $r^j/L_r$ in [BernoulliLines](../comparison/BernoulliLines.md). If
$$
  G+\lceil3b/8\rceil-1\le\frac{\log L_r}{-\log r}\le b^2-2D-G ,       \tag{2}
$$
then for the exact comparison at coefficient $a$ any record limit $f$ satisfies
$$
      V_r(f(t_2)/b)-V_r(f(t_1)/b)
                    \le r^{G-a}\big(V_r(t_2)-V_r(t_1)\big).         \tag{3}
$$
For lines at slopes $b^v$, $v\le0$, use the coefficient bound $1-\lceil3b/8\rceil$ of [UpperDigit](../comparison/UpperDigit.md). At $v=1$ use $G$. For $v\ge2$ use $b^v-vD$ of [SharpLines](../comparison/SharpLines.md). At $v=2$ this gives the upper end of (2) and the increments thereafter exceed it. This proves (3). Constant extensions allow variable entrance and stopping clocks. We will use $V_r(j/b)=(1-r^j)/(1-r^b)$ for $0\le j\le b$.

## 2. One physical cell

Use the rule of ZeroLeadRows, Section 4, with coefficient $a=A-p$ at global clock $pQ+t$, $0\le t<Q$. Keep $a_-=\lfloor b/2\rfloor+3\le a\le a_+=\lfloor39b/50\rfloor+1$. Depth is measured backwards from $(pQ+t+1)P-1$. At the start of a cell assume that the positive part of the depth is at most $jQ+O_b(h)$, $1\le j<b$. Allow the small signed depth and clock errors of ZeroLeadRows in the first cell. In later cells use local clock zero, and allow negative magnitude $O_b(h)$ with the same lower bound there.

There is a hold by input clock $Q$ by the lower argument of ZeroLeadRows. Write $R=Q/b$ and let $t_*$ be the input clock of the first hold. A hold resets to depth $O_b(h)$ at the **same** clock. Two tests give a usable integer $d_0$ with $t_*\ge d_0R-O_b(1)$.

* If $a+j\le a_+$ take $d_0=b-j$ by [BandRows, (6)](BandRows.md). Indeed on the last excess over $jQ$ the coefficient becomes $a+j$, the target is $(b-j)Q$ and the entry is $O_b(h)$. Only the upper projection of [FastBand, Section 3](../comparison/FastBand.md) is needed. This part works below its lower coefficient endpoint as well.
* Alternatively use any $0<d_0<b-j$ with a weight from (2) satisfying
$$
                 r^{a-G}(r^j-r^b)>1-r^{d_0}.                        \tag{4}
$$
Indeed an earlier hold along an unbounded sequence gives the opposite weak inequality by (3) up to that tentative hit. Use the last nonnegative portion, including a possible new entry from below of height $O_b(h)$.

After a reset, any hypothetical next hold must first build up from height $O_b(h)$, also if a sign change intervenes. Through $d_0R$ there are only boundedly many steps after an earlier reset, still giving this allowance. With any other weight $s_0$ satisfying (2), a limiting peak $z$ in units of $P$ on such a portion through $Q$ satisfies
$$
              V_{s_0}(z)\le
                 s_0^{G+d_0-a}\frac{1-s_0^{b-d_0}}{1-s_0^b}.       \tag{5}
$$
Apply (3) from $d_0/b$ to one in the normalized time, with a constant extension if needed. Thus the strict test
$$
                 s_0^{G+d_0-a}(1-s_0^{b-d_0})<1-s_0^{j'}            \tag{6}
$$
for $1\le j'<b$ gives depth at most $j'Q$ at the end and rules out a second hold. A first boundary hold at $Q$ is already a small reset. Fresh negative runs satisfy the estimate of ZeroLeadRows by the reverse bound. Each full cell costs exactly $Q+1$ steps, with the hold at clock $Q$ counted in this cell if needed.

## 3. The last contractions

Once $a+j\le a_+$, [BandRows, Section 3](BandRows.md) gives $j'=\lceil3j/10\rceil$ using the exact prefix $b-j$. For $j=1$ it gives the stronger bound $\theta Q$ with $\theta=\lceil2b/25\rceil/b$. For the next cell from this allowance the end has absolute depth $O_b(h)$ with lower bound $-Dh-o_b(h)$, again with one hold. To specify the use of that proof, its upper caps in the smaller cells require only $a\le a_+$. The first hold is in the last small cell and so late that all remaining clock prefixes on the two-digit subdivision have sum at least $D+\lceil0.86b\rceil$. Thus the post-reset portions stay of size $O_b(h)$. If the first hold instead occurs at input $Q$ the small conclusion is immediate. All lower hit assertions here are supplied by ZeroLeadRows, with the possible extra clock already counted. Further cells from small entries preserve these bounds.

Finish with $L$ cells passing test (3) of ZeroLeadRows. For every pair of inputs with equal corrected phase, the preceding phases in the final run agree at corresponding cells because each earlier full cell had exactly one hold. The same calculation of the total clock including the initial step gives (1). The small first clock and signed allowances are valid after reducing $\epsilon_b$ and spending the bounded number of initial steps for stability. The positive allowance $jQ$ absorbs the $O_b(h)$ changes there, and $j<b$ excludes a hold during these steps.

## 4. Hand bounds from $4096$ onwards

Take
$$
 \begin{gathered}
  r_*= \lceil\log_2 b\rceil,\quad R_*=\lceil\log_2 D\rceil,\quad
  L=8r_*+11,\qquad k=\lceil\log_3\lceil b/5\rceil\rceil,\\
  N=L+k+4,\qquad A=a_-+N-1,\qquad
  G=\lfloor 0.431 b/R_*-1.14\rfloor+1,\\
  E=\lceil0.52\log b\rceil,\qquad
                      J=b-A+G-E-1 .                               \tag{7}
 \end{gathered}
$$
Here and below $\log$ without a base is natural. The lower bound $G$ follows from [PhaseCharge, (3)](../comparison/PhaseCharge.md). It may be increased to any available lower bound through $a_-$. We have $J\ge\lfloor b/2\rfloor+1$, $J<b$, $A\le0.54 b$, and $N<b$. Indeed for $4096\le b\le8192$ use $r_*,R_*\le13$, $G\ge135$ (at $4096$ use $R_*=12$), $k\le7$, $E\le5$. From $r_*=14$ use $k\le r_*$, $E\le0.37r_*+1$ and $0.431\,2^{r_*-1}/r_*>9.37r_*+21$. These estimates persist by increments.

Take the first weight with right endpoint in (2), writing $\lambda=-\log r$. Then $\lambda\le \log b/(b^2-2D-G)$. For $d_0=b-j-e$ with positive integer $e$, (4) follows from
$$
         \frac{e}{b-j}>\lambda\left(a-G+j+\frac e2\right).          \tag{8}
$$
Indeed, using that $\sinh(x)/x$ increases on the positive half-line,
$$
  \frac{1-r^{d_0}}{r^j-r^b}
       \le \frac{d_0}{b-j}\exp(\lambda(j+e/2)).
$$
For $j=J$, $a=A$, take $e=E$. The right side of (8) is at most $\log b/(b-3)$ and the left side is at least $1.04\log b/b$. The exponent $G+d_0-a$ in (5) is one.

For the second weight take $s_0$ at the left endpoint of (2), with $p=G+\lceil3b/8\rceil-1$. Thus $s_0^p=1/L_{s_0}$. Since $p>1$ we have $V_{s_0}(p/b)>s_0$, by the grid formula. Taking $j'=p$ in (6) works. In the next cell take $j=p$, $a=A-1$, $e=\lceil1.12\log b\rceil$. Then $d_0>0$, the right side of (8) is again at most $\log b/(b-3)$, and
$$
                        G+d_0-a>0.08b .
$$
Use $p-G<3b/8$, $A\le0.54b$ and $e\le0.005b$.

We have $s_0<b^{-0.8/b}$. In fact at $s'=b^{-0.8/b}$,
$$
              L_{s'}(s')^p\ge
            \frac{(1-b^{-0.8})b^{1-0.8p/b}}{0.8\log b}>1
$$
using $p\le0.875b+3$ and $b\ge4096$. The last lower bound with $p$ replaced by $0.875b+3$ increases from this endpoint. Thus $s_0^{0.08b}+s_0^{0.2b}\le b^{-0.064}+b^{-0.16}<1$, so the second contraction can take $j'=\lceil b/5\rceil$.

At this point $a+j\le a_+$ and remains so. We can take $k$ further cells to reach $j=1$, as $\lceil3j/10\rceil\le\lceil j/3\rceil$. The two last contractions and $L$ cells of ZeroLeadRows finish, with exactly the count in (7). This proves the asserted width for the larger bases.

## 5. A finite test using the low state digit

For some smaller bases the uniform lower bound in PhaseCharge costs a few more cells than we have available. We give a refinement for the **exact** rule. It takes account of the fact that the arrival digit of a step is the departure digit of the next one.

Use $r=(b-1)/b$ in this section only. Repeat the construction of PhaseCharge, Sections 2–3, with $p_q=r^{s(q)}$, rows of length $b$ and the capped weights
$$
       w_q=\min\left(p_q,\ \min_{1\le i\le q}
                        r^{-b(i-2)_+}p_{q-i}\right).
$$
The total weight through the first $S=b^n$ rows is at least
$$
       (1-E_0)L_r^n,\qquad E_0=2/b+9/b^2 .                          \tag{9}
$$
Indeed the same digit test $(i-2)_+<(Dk-1)/b$ for a loss at a carry of order $k$ applies. At $k=1$ the loss fraction is at most $2(1-r^b)/L_r=2/b$. For $k\ge2$ use $\sum_{k\ge2}(k+1)L_r^{-k}<9/b^2$, since $L_r>0.63b$.

Use the potential in that note, with $\psi(z)=\min(1,3z/2)$. For input $x=(q+1)b-1-u$ and output $x'=(q+l+1)b-1-v$ use states $0\le u,v<b$. The comparison phase is $d=x-t+a-1\bmod D$. If the jump $J=x'-x$ is positive then
$$
             J=bl+u-v,\qquad v\equiv u+l-1-d\bmod D .
$$
For $0\le l\le2$ the potential increase divided by $r^{s(x)+1-J}$ is at most
$$
       C_l(u,v)=\big(l+\psi(u/b)-\psi(v/b)\big)
                                  r^{b(l-1)+2u-v}.                 \tag{10}
$$
Each contributing row weight is at most $p_q$. For $l\ge3$ the quotient is below $0.736$. To check this put $B=r^{-b}\ge e$, $x_0=u/b$, $y=v/b$. The bound before maximizing is
$$
       \big(\psi(x_0)+K_l+B^{l-2}(1-\psi(y))\big)B^{1-l-2x_0+y},
          \qquad K_l=\sum_{i=1}^{l-1} B^{(i-2)_+}.
$$
It is largest in $x_0$ at zero since $K_l\ge2$. Now $K_l/B^{l-2}\le2/e$ by induction. The resulting bound $(2/e+1-\psi(y))e^{y-1}$ is at most $2/e$ for $y\ge2/3$ and below $0.66$ on the remaining interval. A nonpositive jump has nonpositive gain.

For each phase $d$ and state $u$ put an edge to $v$ for each permitted positive jump in (10), with loss $1-C_l(u,v)$. Also allow an edge to every $v$ with loss $0.264$. All edges advance the phase by doubling. For the finite instances used, the script explicitly verifies nonnegativity of the losses. Let $B_k$ be a lower bound on
$$
                   \sum_{j=0}^{k-1} r^j\,\text{loss}_j
$$
along every such length-$k$ path, taking the minimum over all initial phases and states on the cycle. It is found by starting at zero and repeatedly taking the minimum of current loss plus $r$ times the continuation value.

Since $r^{s(t+j)}\ge r^{s(t)}r^j$, summing over all starts of a window gives a weighted loss at least $B_k/k$ times the clock weight up to $O_b(k)$ at the ends. This is a lower bound for the actual loss because $r^{s(x)+1-J}=r^{s(t)+1-a}$ on the exact rule. Any $S$ consecutive clocks have weight at most $L_r^n$. As in PhaseCharge, shifting either spatial endpoint by $o(S)$ costs $o(L_r^n)$ at fixed base. Consequently
$$
                  (1-E_0)r^{G-2}>1-B_k/k                            \tag{11}
$$
excludes a line of slope $b$ at every coefficient through $G-1$. The same test could use a longer path. No claim about independently sampled digits is needed.

## 6. Verification on the shorter interval

The [certificate](verify_half_rows.py) treats $128\le b<4096$. It first finds a common final length $L$ satisfying (3) of ZeroLeadRows for every nonzero cycle, with lowest coefficient $a_-$. The earlier cells are checked starting with $j=\lfloor b/2\rfloor+1$. Each step uses the exact prefix or (4), followed by (6), until $j=1$ and the two last contractions of Section 3. The weight tests use rational numbers on the grid of denominator $10^{20}$. Floating point arithmetic only proposes these numbers. Repeated squaring encloses each power with both roundings, and the tests include $L_r r^{G+\lceil3b/8\rceil-1}\ge1$ and $b r^{b^2-2D-G}<1$.

For 3813 bases the coefficient bound of PhaseCharge, (3), suffices. Five have no nonzero label. For the other 150 bases the script checks a stronger common $G$ on each cycle. On 928 cycles it suffices to use PhaseCharge, (4), with
$$
   \sum_{j=0}^{\ell-1}e^{j/b}
             \le\ell\,\frac{2b+\ell-1}{2b-\ell+1},
       \qquad g>-1.14+0.45 b\,
                 \frac{\sum_t\|d_t/D\|}{\sum_{j=0}^{\ell-1}e^{j/b}} .
$$
The first estimate follows from $e^x\le(2+x)/(2-x)$ for $0\le x<2$. The other 142 cycles use (11), with $k\le14$. Powers in (10) are rounded up, losses and all continuation values are rounded down, on the grid of denominator $10^{10}$. The longest final list has 17 cells and the largest total number of cells is 21. This proves the remaining cases of (1). $\square$
