# Almost every initial height attains the first exact unit speed

Fix a sufficiently large base $b$, put $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and take a minimal stable rotation orbit $\mathcal P$ of a nonzero label. Use $c$ for its first exact unit-speed coefficient as in [FirstUnitCoefficient](FirstUnitCoefficient.md). For $p\in\mathcal P$ consider the recurrence
$$
 x(t+1)=F(x(t))+c-s(t),\qquad x(t)-t+c-1\equiv 2^t p\pmod D . \tag{1}
$$
A successful start has no negative output and $x(t)/t\to1$.

**Theorem.** At every fixed nonnegative clock and each $p$, the unsuccessful starts in (1) have natural density zero in their residue progression. This includes the phases whose terminal record is early. The latter had existence and a logarithmic proximity bound in [RecordLaunches](RecordLaunches.md).

The conclusion concerns the sampling of the initial height. It need not persist under a deterministic selection of a rare height. We prove a change-of-variable estimate explicitly for the particular selections produced by short signed transfers.

## 1. A finite number of prescribed shifts

Here $b$ can be any fixed base. Use fixed integers $a_i$ in
$$
                   V_0=X+a_0,\qquad V_{i+1}=F(V_i)+a_{i+1}. \tag{2}
$$
The index range in this section is fixed. We ignore finitely many inputs for which a digit sum is not defined. Sample $X$ uniformly on $[0,b^N)$. Write $l=\lceil3\log_b N\rceil$, $w=\lfloor(\log_b N)/4\rfloor$, $j_0=\lfloor(\log_b w)/4\rfloor$.

**Low digits.** For each fixed finite list $V_0,\ldots,V_q$, their residues modulo $b^{j_0}$ differ from independent uniforms in total variation by $o_A(w^{-A})$ for every fixed $A$. This is [LowDigits, Sections 1 and 3](../rivers/LowDigits.md) with a fixed correction at each step. We give the details needed for that extension.

Write $X=Z b^l+u$. Except for a fraction $O(N/b^l)$ all positions stay in this prefix, since their total displacement is $O(N)$ in a fixed number of steps. In low coordinates the common addition is $s(Z)$ in addition to the prescribed $a_i$. Replace $u+a_0$ by its residue modulo $b^l$, an independent uniform word, at negligible cost. Subtract a fixed integer $C$ from $s(Z)$ so that each remaining addition $C+a_i$ for $i\ge1$ is nonnegative. If necessary increase $C$ to be positive. The event $s(Z)<C$ has exponentially small probability. As in LowDigits, the law of $s(Z)-C$ can be averaged over consecutive aligned blocks of $b^w$ values at cost $O(b^w/\sqrt N)$, allowing the negligible negative tail to be resampled first. This gives independent uniform low $w$ digits of the initial word and the common addition, independent of the remaining high parts.

In Section 1 there replace the remainder $R_i$ by the sum of the earlier low digit sums and the fixed nonnegative corrections. Its bound $O(1+\log N)< b^{\lfloor w/2\rfloor}$ is unchanged in the adjusted local calculation. Each switch preserving earlier digit sums still preserves the earlier remainders, and the change to the specified next residue is still exactly $D$. Thus the error from that section is $O_q(b^{j_0}\exp(-c_q w/b^{2j_0}))$ for a fixed positive $c_q$. Even after smoothing, the local positions have $O(1+\log N)$ digit sums, since their magnitudes are $O(b^l+N)$. Together these estimates prove the assertion.

**Nearby starts.** Let $m$ be the odd part of $D$. At any fixed starting clock the recurrences (1) without the congruence, started at $X$ and $X+d$ for fixed $d\in m\mathbb Z$, agree after some common number of steps for a set of $X$ of density one. Indeed take any fixed number $n$ of updates. For large $N$ the states stay nonnegative over this finite interval apart from a negligible fraction. Use the low digits just proved with modulus $b^{\lceil2\log_b n\rceil}$ and the gap coupling of [LocalMeeting, Section 1](../rivers/LocalMeeting.md). The additive terms cancel exactly from the gap equation. The limiting upper probability of no agreement through these clocks is $O_b((1+|d|)/\sqrt n)$. Let $n$ tend to infinity after $N$. Negative gaps also follow by translating the first input. An estimate of density zero along the powers implies natural density zero, by enclosing each initial interval in the next power interval. One can then restrict to any fixed progression. For any fixed finite set of possible gaps the assertion holds simultaneously.

## 2. The change of variable after a signed passage

Take (2) with fixed $q\ge1$ and fixed integers $u_0,u_1$. Put
$$
 R(X)=V_q-X+u_0,\qquad
 Y(X)=X+u_1-F_+(R(X)),\qquad F_+(z)=z+s(\max(0,z)). \tag{3}
$$
Thus $R(X)$ is a constant plus the sum of $q$ digit sums. The extension to negative $z$ is for counting only. We will also use the simpler choice $Y(X)=V_q$.

**Lemma.** For either choice of $Y$ the following hold.
* Every set of natural density zero has preimage of density zero under $Y$.
* Fix a positive integer $d$. For $X$ uniform on $[0,b^N)$ the jumps $|Y(X+d)-Y(X)|$ have uniformly vanishing first-moment tails as $N\to\infty$. Explicitly, for $J=|Y(X+d)-Y(X)|$,
$$
                   \lim_{K\to\infty}\limsup_{N\to\infty}
                         \mathbb E[J{\bf1}_{J>K}]=0. \tag{4}
$$
Both statements hold on restricting $X$ to a fixed residue progression. In addition $R(X)<0$ occurs only on a set of density zero, since even $s(V_0)$ tends to infinity in probability.

**Proof.** We give the estimates on all integers, which suffice for a progression. On $[0,b^N)$, $Y(X)=X+O(N)$ for both choices, after assigning arbitrary fixed values to any undefined initial exceptions. Omit $X<2N^2$ in the argument, at negligible cost even in (4).

For fixed large $j$ through $j_{\max}=\lceil5\log_b N\rceil$ make the following exclusions, with a constant $C_1$ sufficiently large for the fixed data:
$$
 \begin{array}{ll}
 \text{(i)} & V_i\text{ within } b^{j/2}+C_1j
               \text{ of a multiple of }b^j,\quad 0\le i<q,\\
 \text{(ii)}& R(X)\text{ within } C_1j
               \text{ of a multiple of }b^j\quad\text{for (3)} .
 \end{array} \tag{5}
$$
If these exclusions do not occur then, simultaneously for all $|d|\le\min(N^2,b^{j/2})$,
$$
                |Y(X+d)-Y(X)-d|\le C_2 j . \tag{6}
$$
For (i), induct in (2). No digit at place $j$ or higher changes, and each digit sum changes by at most $Dj$. Thus $|R(X+d)-R(X)|\le qDj$. Condition (ii) keeps the high digits fixed for the last application of $F_+$ and prevents a sign change. This proves (6).

Let $p_{j,N}$ be the probability of an exclusion. For every fixed integer $a\ge0$ we have
$$
          \lim_{k\to\infty}\limsup_{N\to\infty}
                    \sum_{j=k}^{j_{\max}} j^a p_{j,N}=0. \tag{7}
$$
Here are bounds for both exclusions.

For (i) fix the quotient of $X$ by $b^{2j}$ and vary its lower word $u$. For each $V_i$ there are only boundedly many possible quotients by $b^{2j}$, with bound depending on $q$. In fact after fixing all earlier quotients the expression for $V_i$ is $u+C'+O_q(j)$, with the earlier high digit sums included in $C'$ and only the lower digit sums in the error. This gives at most three possible next quotients for large $j$. Thus on the whole block the probability bound for (i) is $O_q((b^{j/2}+j)/b^j)$ by summing over the finitely many quotient histories. The omitted small inputs can always be charged separately.

For (ii) use three ranges.
* For $j\le j_0$, apply Section 1 to $V_q-V_0$. Its uniform residue gives $O(j b^{-j})+o_A(w^{-A})$.
* For $j_0<j\le j_1=\lceil3\log_b l\rceil$, the same event implies proximity to a multiple of $b^{j_0}$. Its bound is $O(j b^{-j_0})+o_A(w^{-A})$. Since $j_1=O(\log w)$, the weighted sum in this range tends to zero.
* For $j>j_1$ use $X=Z b^l+u$ as above. Off an event of probability $O(N/b^l)$, $R(X)=q s(Z)+O_q(l)$, including fixed constants. The probability of (ii) is
$$
                     O_q((l+j)(b^{-j}+N^{-1/2})+N/b^l). \tag{8}
$$
Indeed the law of $s(Z)$ has sum of absolute adjacent differences $O_b(N^{-1/2})$ by the smoothing bound in LowDigits, Section 3. In particular any one residue modulo $M$ has probability at most $1/M+O_b(N^{-1/2})$, by comparing to the mean on successive aligned blocks and summing the variations. Each required residue for $q s(Z)$ has at most $q$ preimages modulo $b^j$, giving (8). The sum of the terms involving $b^{-j}$ with weight $j^a$ is $O_a(l(1+j_1)^a b^{-j_1})=o(1)$, and the remaining terms also have vanishing weighted sum. This proves (7).

Outside the exclusions for all $j\ge k$, two inputs with equal outputs, one of them the sampled $X$, must be at bounded distance depending on $k$. Indeed the distance $|d|$ is $O(N)$ for inputs in the sampled range. Choose $j=\max(k,\lceil2\log_b(2+|d|)\rceil)$ in (6). Equality implies $|d|\le C_2j$, proving the bound. Thus for any set of density zero, its $o(b^N)$ members in the output range account for $o(b^N)$ sampled inputs off the exclusions, at fixed $k$. Now use (7). This proves the preimage assertion.

For fixed $d$, at each sufficiently large $j$ the probability of a jump greater than $d+C_2j$ is bounded by $p_{j,N}$ and the negligible small-input exception. Summing the tail bounds up to $j_{\max}$ and using (7) with weight $j$ gives (4) up to this cutoff. Beyond it use the deterministic jump bound $O(N)$ and a sharper last exclusion. In fact $|R(X)|\ll N$ and $|\Delta R|\ll j_{\max}$ off (i). Even without (ii), the digit sums of these two arguments of $F_+$ are both $O(j_{\max})$. Thus at this cutoff one can drop (ii) altogether in (6), increasing $C_2$ by a fixed factor. The remaining probability times $N$ tends to zero by (i). This proves (4). $\square$

## 3. From successful values to typical starting heights

Use the following consequence of the lemma. Suppose at a fixed clock and phase we have a sequence of successful values $Y(X)$ of the form just considered, for $X$ on a progression of fixed step $d$ outside a density-zero exceptional set. All but a proportion tending to zero of the values in the required height progression are within a bounded distance of a successful value, in the following order of limits:
$$
          \lim_{K\to\infty}\limsup_{M\to\infty}
          \frac1M\#\{x\le M:\text{no such value within }K\}=0 . \tag{9}
$$
Here it even suffices to count $x$ on all integers in $[0,M]$. Indeed $Y(X)=X+O(1+\log(2+X))$. Run through consecutive progression inputs up to $2M$ and join their values by intervals. They cover $[0,M]$ apart from a bounded initial segment, regardless of monotonicity. The intervals longer than $K$ have total length $o_K(M)$ in the sense of (9), by (4) and comparison with the next power range. Intervals of length at most $K$ with a bad endpoint account for only $o(M)$ integers at fixed $K$. Every other point is covered as asserted.

By Section 1, outside a further set of density zero at each fixed $K$, a start on the required progression meets any such nearby value on that progression at equal clocks. To be precise one may bound the failure fraction by the finite union over all allowable gaps of magnitude at most $K$, first taking a fixed observation length, then letting it grow. An input tending to infinity stays nonnegative on every such fixed initial interval. Success of the nearby value then implies success of the original one. Taking $K$ large in (9) proves the density-one statement at the specified clock.

Apply this argument first at clock two. If the record for $p$ is a miss, every sufficiently large start at clock one in that phase succeeds by RecordLaunches, Section 2. Their next inputs have the simpler form (2) on a progression. If the record is an early hit $(\tau,w_*)$, put $X=Dn$ and begin with
$$
 V_0=X-2-c-F(w_*)-s(\tau-1).
$$
Read $V'=F(V)-c-s(i)$ for $i=\tau-2,\ldots,0$ and then take a final $V_\tau=F(V_{\tau-1})$. In the notation of (3) put
$$
              R(X)=V_\tau-X+1-c,\qquad
              Y(X)=X+c-3-F_+(R(X)).
$$
These are exactly $-1-z_1$ and $z_2$ in [RecordLaunches, (6)](RecordLaunches.md) whenever $R(X)\ge0$. In that case the value at clock two is successful for large enough $X$ and has the prescribed phase. The excluded negative case has density zero by the lemma, so (9) and the subsequent argument apply.

At each earlier clock the finite number of exact steps up to clock two has the form (2). The preimage assertion of Section 2 transfers density one backwards, since the first few steps are nonnegative at all sufficiently large inputs. To move one clock forward from any fixed clock of density-one success, use (9) on the images (2) of these successful starts, with the density-zero exceptions now allowed in the input progression. This proves the theorem for all fixed clocks. $\square$

## 4. A consequence at the change of speed

At order $n+1$ in [FiniteClasses](../rivers/FiniteClasses.md), replace the comparison coefficient $a=c+2$ by $a=c+1$ and $A=b+c$ by $A=b+c-1$. Then the first hit in (2) there, for $|z(0)+B|\le\epsilon_b B$, again has a single stabilized early record per tag. In fact [SpeedBRecords](SpeedBRecords.md) and [BoostedShift](BoostedShift.md) apply with $c-1$ in place of $c$. If this is below $a_0$, it is only one unit below and the same estimates hold: the upper bounds use $c-1\le C$, the strict speed inequality $U+(c-1)/b\le1-\omega+o(\omega)$, and the lower part uses $|c-1|\le b/5$ eventually by the strict asymptotic margin in RaisedCoefficient. The subcritical estimate after the first hit also holds since the coefficient decreased.

Write $B=b^n$, $R_0=B/b$ and let the first hit of zero in the original signed coordinate $z$ have data $t=R_0-\tau$, $z=w_*$. In coordinates relative to $R_0$ the remaining nonnegative part of the clock $0\le i<(b-1)R_0$ has coefficient $c$. On the way to this first local clock, put $X=D(n+1)$. The deficit immediately after the hit and its following steps before local clock zero are
$$
        V_0=X-2D-2-c-F(w_*)-s(\tau-1),\qquad
        V'=F(V)-2D-c-s(i),\quad i=\tau-2,\ldots,0 .
$$
Indeed $s(R_0-1-i)=D(n-1)-s(i)$ and the negative position has order $n+1$. The deficits stay positive to clock zero for large $n$. With $V_\tau=F(V_{\tau-1})$ the local state at clock two is exactly the value (3) with $u_0=1-c$, $u_1=c-3$, provided the intermediate $R(X)$ is nonnegative. These formulas use $s(R_0+i)=1+s(i)$ for the first local inputs.

Thus for a density-one set of integer orders $n$, **all** the indicated displacements, simultaneously over the finitely many tags, join a successful ordinary comparison at $c$ by the second local clock. This follows by the preimage assertion applied to the density-zero exceptional set at clock two. There is no independence assumption on the input displacements. The local phase is the tag at $R_0$, which is in the same minimal orbit. The ordinary comparison here can be continued mathematically beyond the end of the local clock interval. Agreement with the original transfer is asserted only on that interval.

In fact its value at physical clock $B$ is the canonical value at target $(b-1)R_0$ on this translated comparison, with error $O_b(n)$ relative to that target. The input at local clock two is $O_b(n)$, so its first cut of size $R_0$ has a record by [FirstUnitCoefficient](FirstUnitCoefficient.md). Otherwise the delay bound there would preserve a gap of a fixed positive fraction at every later power and contradict success. The ensuing records are determined by the deadline tags. Their bounded first-hit data or bounded misses give the stated error at the deadline. Here $z$ never reaches $B$ first, by the same upper cell estimates at $c$.

This conclusion does not address all input phases at all orders, nor does it exclude a density-zero set of unsuccessful starts from being selected by a physical river. The [integer checks](verify_typical_launches.py) compare the two choices of signed orders, the residual expressions and the deterministic gap estimate.
