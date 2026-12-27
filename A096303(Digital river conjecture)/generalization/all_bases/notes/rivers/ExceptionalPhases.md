# How many phases must allow two layers of exceptions?

Use $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$ and $T_e(x)=x+s(x)+e$ on $x\ge0$, $x+e>0$, for an integer $e\ge0$. On one nonzero doubling label of $x+e\bmod m$ let $\ell$ be its period. As in [RecordRuns](RecordRuns.md), the negative stable lift splits into $g$ cyclically ordered minimal rotation orbits of size $u=\ell/g$ under doubling by a sufficiently high power-of-$b$ number of steps. Here $g$ is the largest divisor of $\ell$ supported on the prime divisors of $b$.

Use the full-cycle coefficients $a_0,C$, their gap $\Delta=C-a_0$, and on the minimal orbits the first exact unit coefficients $c_r$ of [FirstUnitCoefficient](../comparison/FirstUnitCoefficient.md) and their finite lower bounds $d_r$ of [FiniteUnitBracket](../comparison/FiniteUnitBracket.md). In particular $0\le c_r-d_r\le2$. Call a tag successful from a given initial height when the ordinary comparison at $c_r$ from that height and clock zero, with that tag as initial phase, remains nonnegative and has asymptotic speed one. Let $\mathcal E$ be the set of orbits on which

* the record of **every** tag at $c_r$ is early, and
* every tag admits arbitrarily large unsuccessful initial heights.

The second condition concerns exceptional individual heights. By [TypicalLaunches](../comparison/TypicalLaunches.md) the unsuccessful set has density zero on each phase progression. Define
$$
      \mathcal E_2=\{r\in\mathcal E:c_r=d_r,\quad C-c_r\ge2\},
                     \qquad S_2=u|\mathcal E_2|.
$$

**Theorem.** There is an absolute constant $c_*>0$ such that for all sufficiently large integer bases, if at any fixed drift there are more than $\ell$ permanent meeting classes on this label, then
$$
                       \boxed{S_2\ge c_* \log b .}                  \tag{1}
$$
There are additional restrictions.

1. If $g<(\log b)^6$, then **every** minimal orbit is active (at least one early tag) and satisfies $c_r=d_r$, $C-c_r\ge2$. At least one of those orbits belongs to $\mathcal E_2$.
2. If $\ell>b/2$ then $g\le4$ and $S_2>b/8$.
3. If $\ell\le b/2$, a positive lower density of heights must support the two-layer transients of Section 3 simultaneously for every length in [LateEscape, (2)](LateEscape.md). These heights need not use the same orbit at each length.

Thus if $S_2=o(\log b)$ on a family of labels in increasing bases, their class counts are eventually bounded by the respective periods, uniformly over the drift. The argument is about the excess over the period. The full conjecture asks for a single class.

## 1. Two losses and the numerical margins

By [ConstantExcess, Section 3](ConstantExcess.md), in proving necessity we may take $\ell\ge b^{3/4}$. We take $b$ sufficiently large, then all orders sufficiently large at that base. Write $L=\log b$, $P=b^h$, $Q=P/b$, $R=Q/b$. We have $U=1/2+o(1)$, $C/b\le-0.007$ by [HalfCell, Section 1](HalfCell.md) and $\Delta=o(b)$. In particular $\omega=1-U-a_0/b\ge0.506$ for large bases. We use two losses, each on one minimal orbit $r$, at order $n=h-1$.

At coefficient $c=c_r$ with $c+1\le C$ put
$$
               J_1=\lfloor0.504 b\rfloor,\qquad
               K_1=\lfloor0.502 b\rfloor .
$$
At $c+1$ take the loss
$$
       Z_1(r,n)=|\mathcal H_{1,n}|-|\operatorname{im}G_{1,n}^{K_1}|
$$
with high-miss threshold $J_1Q/b$ in a single cell of size $Q$. The map $G_{1,n}$ is the regular partial function between high records in HalfCell. Its proof in Section 2 applies with these slightly smaller constants. Indeed $K_1+10+3\Delta<J_1$, and the first-cell parameter $1-U-c/b-J_1/b$ has slack greater than $0.001$. The argument at $c$ for an entry up to $J_1Q/b$ uses the upper estimate at $c-1$ and the polynomial-entry dichotomy at $c$. The integer gap $C-c$ need not be one. The upper mean over the exponent satisfies
$$
                              \langle Z_1(r)\rangle\le u.           \tag{2}
$$

We record a precise way to force $Z_1(r,n)\ge K_1$. Consider a nonnegative exact portion at $c+1$ of the indicated orbit, ending at $dQ$, $0.99b\le d\le b$. Allow an entry up to $J_1Q/b$ at any clock. Assume the terminal height $w$ satisfies
$$
                  J_1Q\le w\le(d-3)Q                               \tag{3}
$$
and the path has not reached $dQ$. Project high cuts **from index three** as in [LinearClasses, Section 1](LinearClasses.md). Indeed its first cell gives at most $Q+(2+3\Delta)R+O_b(h)$ and its second gives at most $2Q+O_b(h)$, by the same four-period exclusion as in HalfCell at $c+1$. A low cut at an index $a$ from three through $K_1+3$ reduces the coefficient to $c$ when time $aQ$ and position $(a-1)Q$ are removed. The reduced entry is at most $J_1Q/b$. The original endpoint would then be at most $(a+2+3\Delta)Q+O_b(h)$ or be $(d-1)Q+O_b(h)$. Both contradict (3). A later low cut is compulsory by the terminal upper bound. Thus a chain of at least $K_1+1$ high records ends at a missing successor. A longest chain in its component loses at least $K_1$ members from the $K_1$th image. This proves the assertion, including for the larger entry allowance. If the first low cut precedes the start, the low-cut reduction uses the last actual nonnegative portion in the translated coordinates and the same small entry allowance.

At $c+2\le C$ use **different** internal constants for the second loss:
$$
 J_2=\lfloor b\omega/100\rfloor,\qquad K_2=\lfloor J_2/20\rfloor,\qquad
 Z_2(r,n)=|\operatorname{im}G_{2,n}|-
                          |\operatorname{im}G_{2,n}^{K_2+1}|.
$$
Here the high-miss threshold is $J_2 Q/b$. The loss and the partial function are exactly those of [LogarithmicCount, (3)](LogarithmicCount.md). Consequently
$$
                 \langle Z_2(r)\rangle\ll (b/L)u .                  \tag{4}
$$
We use $K_2\gg b$ and $K_2\le b/2000$, since $0.506\le\omega\le1$. Each unavailable loss is set to zero.

## 2. When there are few rotation orbits

Suppose $g<L^6$. Any inactive orbit already gives one class by RecordRuns, since every run there meets that orbit. Assume all are active. By [LowerTerminal, (6)](../comparison/LowerTerminal.md) adjacent first coefficients satisfy $c_r\le c_{r+1}+3$. Hence
$$
           A=\min(C,2+\max_r c_r),\qquad
                 0\le v_r=A-c_r\le3g+2 .
$$
Use this lower terminal coefficient as in LowerTerminal, Section 4. Its table has at most $\ell$ entries even if there are bounded misses. Use blocks with indices $g+4,\ldots,0$ in descending order, with coefficients $A+j$. If the entrance procedure succeeds at arbitrarily large heights, every fixed finite set of starts is covered by these $\ell$ entries at some placement. This follows by putting the final block before a sufficiently high power with effective drift $P-Dh-A$ as in [RankIntervals](RankIntervals.md), or by a prefix of this weight with enough final maximal digits. Thus excess over $\ell$ requires at least one failed entrance at each sufficiently large height.

On such a path the orbits after the single repetitions at $4\le j\le g+3$ include all $g$ orbits. These repetitions and the unaccepted entrances on the next blocks are given by LowerTerminal, Section 4. On orbit $r$ the input clock $t$ of the repetition satisfies
$$
 (j+v_r-k_r)Q<t<(j+v_r)Q,\qquad
                           k_r=\min(v_r,2-(c_r-d_r)).
$$
Indeed this is (8) of FiniteUnitBracket with $A$ as reference. When the lower endpoint exceeds $jQ$, removing that prefix in time gives coefficient $d_r+2\le A$, enough for a signed near hit. The upper endpoint is the one at $c_r$. In particular $k_r=0$ is impossible.

If some fixed orbit has $k_r=1$, subtract $(j+v_r-1)Q$ in time on the final nonnegative portion after its reset. It has coefficient $c_r+1$, polynomial entry and horizon $dQ=(b-j-v_r+1)Q$. The next block must have a repetition before $(j-1+v_{r+1})Q=O(L^6 Q)$. A depth at most $0.506P$ at the beginning of that next block is impossible by [SpeedEnvelope, (9)](../comparison/SpeedEnvelope.md). Indeed $1-U-(A+j-1)/b-0.506\ge0.0005$, and the exclusion lasts longer than any fixed power of $L$ in units of $Q$. It also excludes the same hit from a fresh entry. Thus the present endpoint exceeds $0.506P$. It is below $(d-3)Q$ because the left entrance of LowerTerminal has width a positive fraction of $P$ and $b-d=O(L^6)$. A previous hit of $dQ$ is excluded by the reverse bound after complementation. This gives (3) and $Z_1(r,h-1)\ge K_1$ for this **same orbit** at every sufficiently large height. But $u<b/2<K_1$ by HalfCell, contrary to (2). We conclude that $k_r=2$ for all $r$, proving the coefficient assertions in part 1. LateEscape, applied independently at the original reference $C$, requires an orbit in $\mathcal E$. Every such orbit now belongs to $\mathcal E_2$.

## 3. A second layer in the final block

Assume $\ell\le b/2$ and the excess hypothesis. At each sufficiently large height take the widened entrance test in LateEscape, Section 4, at $\lambda=0.505$. Every permitted length $q$ must have a failure. Since the set of tags and orbits is finite at fixed base, the last minimal rotation orbit $r$ of every such failure belongs to $\mathcal E$ at all sufficiently large heights. Indeed a missing early tag is impossible. If all sufficiently large launches on some tag succeed, the visit to it in that proof contradicts $u_j>0.504Q$ as $h$ grows.

By (2), the heights with $Z_1(r,h-1)\ge K_1$ for **any** orbit have upper density at most
$$
                   \ell/K_1\le0.5/0.502+o(1)<0.997 .
$$
Fix any remaining sufficiently large height. We claim that in the final block of **every** failure, in the notation $X,u_j$ of LateEscape, (7),
$$
             u_j>1.503Q\qquad(0\le j\le m_0=\lfloor0.0006 b\rfloor).
                                                                    \tag{5}
$$
Otherwise subtract $jQ$ in time and $(j+1)Q$ in position. The last nonnegative portion has coefficient $c_r+1$, initial height at most $0.503Q$ or a fresh $O_b(h)$ crossing, and horizon $dQ=(b-j)Q$. Its terminal height is at least $(0.505 b-j-1)Q-1\ge J_1Q$. The gap below $dQ$ exceeds $3Q$ since $q-v\gg b$ in the notation of LateEscape, and no hit of this target occurred. The position prefixes add exactly on all these inputs. Thus (3) gives $Z_1(r,h-1)\ge K_1$, contrary to the height selection. This proves (5).

The upper bound (7) of LateEscape now requires $r\in\mathcal E_2$. Moreover
$$
                         Z_2(r,h-1)\ge K_2 .                         \tag{6}
$$
To check this subtract $2Q$ from $X$ in position, keeping the clock. Its initial excess, if nonnegative, is below $2b$ by LateEscape. At clock $Q$ the excess is $u_1-Q>0.503Q$. From then on it stays positive, since any decrease of $X$ to the final clock is $o_h(Q)$ by complementation below $P$ at the fixed base. The last nonnegative portion therefore starts by $Q$ with polynomial height and has coefficient $c_r+2$. At every $jQ$, $2\le j\le m_0$, the excess is
$$
                       (j-2)Q+u_j>(j-1+0.503)Q .
$$
All these cuts are high for the second loss, while the last cut at $P$ is low since $X(P)<P-(q-v)Q$. No earlier hit of $P$ was possible in this coordinate. This gives at least $m_0-1\ge K_2+1$ successive high records ending at a missing successor. The component contributes at least $K_2$ to $Z_2$ by [QuantitativeImages, Section 2](../comparison/QuantitativeImages.md). This proves (6).

The selected heights have lower density at least $0.003$. Summing (6) over the eligible orbits and using (4) gives
$$
                   0.003 K_2\le\sum_{r\in\mathcal E_2}
                      \langle Z_2(r)\rangle\ll b S_2/L .
$$
This proves (1) for $\ell\le b/2$.

## 4. The other half of the period range

Suppose $\ell>b/2$. A point of the label has reduced denominator $n\mid m$ and $\ell$ is the order of two modulo $n$. Thus $n>b/2$ and $n=m=D$, so $b$ is even. The order divides $\varphi(n)<b$ and is above $b/2$, so $\ell=\varphi(n)$. The unit group modulo $n$ is generated by two. It follows that $n=p^a$ for one odd prime $p$. Indeed two different prime factors would give at least four square roots of unity by the Chinese remainder theorem, impossible in a cyclic group. The image modulo $p$ is still generated by two. Hence $2^{(p-1)/2}\equiv-1\bmod p$. Reducing $2,4,\ldots,p-1$ to signed representatives of magnitudes at most $(p-1)/2$ gives all these magnitudes once. Multiplying gives
$$
             2^{(p-1)/2}\equiv(-1)^{(p-1)/2-\lfloor p/4\rfloor}
                    \pmod p .
$$
Thus $p\equiv3$ or $5\bmod8$ and the two-part of $p-1$ is at most four. Since $b=p^a+1$, the only prime dividing both $b$ and $\ell=p^{a-1}(p-1)$ is two. This proves $g\le4$. Section 2 now gives $S_2\ge u\ge\ell/4>b/8$ and finishes the proof. $\square$

The [finite checks](verify_exceptional_phases.py) cover the two timing margins, the occurrence of a full rotation orbit and the elementary order calculation. They do not decide the sets of unsuccessful launches.
