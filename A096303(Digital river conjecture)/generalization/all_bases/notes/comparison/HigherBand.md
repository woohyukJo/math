# A fixed number of exits at higher power speeds

**Status.** Hand proof candidate for a band of coefficients at each speed $b^v$ indicated below. The number of exits is bounded at a fixed base. Hits of lead zero and bounded misses are both allowed. We impose no phase restriction.

Let $b\ge128$, $D=b-1$, $s=s_b$ and $F(x)=x+s(x)$. Take integers
$$
       3\le v\le b/16,\qquad B=b^v,\qquad a_B=B-vD,\qquad
       A=a_B+C,\qquad
       \lceil b/2\rceil+v+5\le C\le\lfloor4b/5\rfloor .                \tag{1}
$$
Write $L=b^n$, $S=L/B$ and let the order $n$ tend to infinity. Start at clock zero. At clock $t$ with $-L\le x<L$ use
$$
   x'=\begin{cases}
      F(x)+A-s(t),&x\ge0,\\
      x+Dn-1-s(-1-x)+A-s(t)+p_t,&x<0 ,
   \end{cases} \qquad
              0\le p_t\le 1+s(t)-s(t+1).                            \tag{2}
$$
The additions are integers and can depend on the path. Stop at the first hit of $L$, or at clock $S$.

**Theorem.** There are constants $\epsilon_b>0$ and $K_b$ such that, from every integer $|x(0)|\le\epsilon_b L$, the chart is valid through the last input and exactly one of the following holds at all sufficiently large orders.

* There is a hit $x(S-\tau)=L+w$ with $0\le\tau,w\le K_b$.
* There is no hit and $0\le L-1-x(S)\le K_b$.

Thus there are only $O_b(1)$ distinct records even if the coefficient ranges through the whole band. A record includes the clock and value of the stop. The same constants can be used for all the finitely many choices in (1).

## 1. Two weights and a cell bound

For $\lambda>0$ put $r=\exp(-\lambda)$, $Z=\sum_{i=0}^D r^i$, $p=\log Z/\lambda$. Write $V$ for the cumulative digit mass of [BernoulliLines](BernoulliLines.md), so that $V(bx)=ZV(x)$ and the $j$th digit has mass $r^j/Z$, numbering digits from zero. For a record limit $f$ of the ordinary comparison at coefficient $a$, in the same units on both axes, we have
$$
       V(f(t)/B)-V(f(u)/B)
            \le r^{a_B-a}\big(V(t)-V(u)\big),\qquad
               D(B/b-1)\le p\le D(B-1).                            \tag{3}
$$
Indeed the positive power line coefficients are $b^j-jD$ by [SharpLines](SharpLines.md). The two slopes of their supporting polygon at $j=v$ are the displayed endpoints. For $j\le0$ the corresponding supporting value is at most $a_B-vD(B/b-1)\le-B$, while the lower bound on such coefficients from [UpperDigit](UpperDigit.md) is higher. Apply (4) of BernoulliLines and divide the spatial mass by $Z^v$. This also gives (3) on arbitrary nonnegative portions with initial and final constant extensions.

Use subscripts $0,1$ for the weights with $p_0=D(B-1)$ and $p_1=D(B/b-1)$. The positive solutions are unique, by strict monotonicity of $p$. Jensen's inequality gives
$$
     \frac{\log b}{p_i+D/2}\le\lambda_i\le\frac{\log b}{p_i},
       \qquad \lambda_0/\lambda_1<1/b,\qquad b\lambda_1<0.001 .     \tag{4}
$$
For the last bound one may use $(\log b)/b\le5/128$.

Set $j=\lceil b/10\rceil$, $\theta=j/b$. A nonnegative portion entering through time $S$ at height at most $\theta L$ has peak strictly less than $(1+\theta)L$ through $S$, at coefficient $A$. For this assertion we also allow the coefficient to decrease to any fixed value at most $A+1$ **on the excess over $L$**, using the excess as the new state. Indeed $s(L+z)=1+s(z)$ for $0\le z<L$. This convention permits application after a matched translation.

Here is the limit calculation proving the strict bound. Suppose a violation occurs on unbounded orders. Write $t$ for a limiting first hitting clock of $L$ divided by $S$ and $z=1-t$. Put $M_i(z)=1-V_i(1-z)$. Up to first hit, (3) gives
$$
 M_0(z)\le1-r_0^C(1-V_0(\theta)).
$$
The last excess reaching $\theta L$ starts at size $O_b(n)$, at a time no earlier than the first hit. By (3) at the second weight it would require
$$
                  V_1(\theta)\le r_1^{-C-1}M_1(z).                 \tag{5}
$$
These inequalities use compactness of the two portions separately. The one-step errors tend to zero in the indicated units.

At the digit boundary, $M_i(\theta)=r_i^{b-j}V_i(\theta)$. Since $1-V_0(\theta)$ is the first $b-j$ digit masses multiplied by $r_0^j$,
$$
 \begin{split}
 M_0(z)-M_0(\theta)
 &\le (1-V_0(\theta))(r_0^{-j}-r_0^C)\\
 &\le \lambda_0(C+j)<0.91\lambda_1 .
 \end{split}                                                        \tag{6}
$$
Indeed the middle expression is at most $1-r_0^{C+j}$. Thus $z<\theta+1/b$ since a whole further digit costs at least $e^{-0.001}/b$. Within that next digit the two increases are ordered by
$$
  M_1(z)-M_1(\theta)\le
   (r_1/r_0)^{D-j}(Z_0/Z_1)
                 \big(M_0(z)-M_0(\theta)\big)
                           \quad(\theta\le z<\theta+1/b).
$$
This follows because the digits at the stronger weight are stochastically smaller, as seen by coupling each digit through its cumulative probabilities. The remaining factor is the ratio of the two masses of the digit. Consequently the right side of (5) is at most
$$
             r_1^{b-j-C-1}V_1(\theta)+0.91 e^{0.002}\lambda_1 ,
$$
also if $z<\theta$. Yet $V_1(\theta)\ge\theta$ and
$$
 \theta(1-r_1^{b-j-C-1})
       \ge e^{-0.001}\theta(b-j-C-1)\lambda_1
       \ge e^{-0.001}(b/10-2)\lambda_1/10>0.91 e^{0.002}\lambda_1 .
$$
This contradicts (5). The comparison inside a single additional digit lets the cell bound use an interval of coefficients of length proportional to $b$.

## 2. Projection of early hits

Fix an integer $k\ge3$ with $A+1-D(k-1)\le-27D$. On $b^k$ successive time intervals of length $M=S/b^k$ use matched spatial intervals of length $BM$. At index $i$ subtract $iM$ and $iBM$. On a nonnegative excess below $BM$ the coefficient stays $A$ by the matching digit sums. Above the next boundary, until the excess reaches $\theta BM$, its coefficient is $A+s(i+1)-s(i)\le A+1$. Consequently from initial height at most $\theta L/b^k$ on any nonnegative portion, the bound of Section 1 propagates through the entire list. Crossings start at $O_b(n)$. The argument also permits later entries up to that initial height, since they begin below the current pivot or within the allowed excess.

At the cuts $I_q=qS/b$, $Y_q=BI_q$ for $1\le q\le b$, a hit of $Y_q$ by $I_q$ is confined to the preceding interval of length $M$. The time prefix there has weight $q-1+D(k-1)$ and the prefix at $Y_q$ has weight at most $q$. Thus every excess over $Y_q$ in that interval has coefficient at most $-27D$. The linear bound of [ExplicitCeilings, Section 1](../rivers/ExplicitCeilings.md) gives excess $O_b(n)$ at $I_q$, including the case of a fresh crossing.

For the hit of $L$ by $S$ take the last nonnegative excess over $Y_{b-1}$ from time $I_{b-1}$ through that first hit. Its entry is $O_b(n)$ by the preceding estimate or a fresh crossing. Subtracting both prefixes gives the same hit pair at order $n-1$, with the smaller input allowance $\theta b^{n-1}/b^k$ for large $n$. Thus the sets of hit pairs from ordinary portions at any starting clock through $S$ with the specified initial allowance are nested, from some order on. The first such set is finite, so all these pairs are bounded. In (2), every fresh entry into the ordinary chart is $O_b(n)$ by the formula and the bound on $p_t$. This proves the hit assertion for $\epsilon_b\le\theta/b^k$.

## 3. A lower barrier and the exceptional carries

We give a lower estimate on nonnegative inputs with any additional nonnegative gains at coefficient $a\ge A-1$. Write $c=a-a_B$, $m=\lfloor b/2\rfloor$ and
$$
               W=2B+(v+1)b+m,\qquad x\ge Bt-W .                    \tag{7}
$$
The barrier holds from a nonnegative start at clock zero, one or two. It can also be started at any later input satisfying (7). During recovery from a loss it can be replaced by $x\ge Bt-O_b(1+\log(2+t))$. The state stays nonnegative. At a target $Y_*=q b^r$, $1\le q\le b$, with deadline $T_*=Y_*/B$ and start no later than that deadline, we may stop on first attainment. In the absence of a hit (7) holds at the deadline itself.

For $0\le w\le W$,
$$
                 F(w)\le W+\lceil b/2\rceil+v+3 .
$$
Split at $2B$ and $2B+(v+1)b$. Below $2B$ use $s(w)\le1+vD$ and above it use the largest possible lower digit in each of the last two parts. For $x=Bt-1-w$ satisfying (7), subadditivity in the complement below $Bt$ gives
$$
                  Bt+B-1-x'\le F(w)-c+1-D\nu_b(t)<W .
$$
Here $\nu_b(t)$ counts final zero digits and $c\ge\lceil b/2\rceil+v+4$. The strict inequality when $\nu_b(t)=0$ uses $w<W$ at the input and the bound on the last part at $W-1$. In detail the preceding part has $F(w)\le 2B+(v+1)b+v+b+1$, below $W+\lceil b/2\rceil+v+3$.

From $x\ge Bt$ with no differing digit in positions $v$ and higher we have $x'\ge Bt+a$, sufficient for (7). Otherwise let the highest differing position be $v+j$ and $Y=BT$ the next multiple of $b^{v+j}$ above $Bt$. Then $T=t+u$, $u\ge1$, $\nu_b(T)=j$, and $x=Y+z$, $z\ge0$. A loss on this step puts $x'<Y$, with
$$
   W+B(u-1)\le Y-1-x'\le K-a-2-F(z)-s(u-1),\qquad K=Dj .            \tag{8}
$$
In particular $K\ge2B$, $j\ge b^2$, and the loss is close to the carry in time. Positivity at all steps where the right side of (7) might still be negative follows directly from $a>4$ for the first three clocks.

Return to or above $Y$ before $T$ restores (7). While below $Y$ and before $T$, $r=Y-1-x$ satisfies
$$
                         r'\le F(r)-a-vD-s(T-1-t) .
$$
We have $r\le1.02K$. For $l=\lceil\log_b K\rceil\le6$, the floor $K$ is invariant. Otherwise round $K$ up to a multiple $Z$ of $b^{l-2}$, so $Z\le(1+1/b)K$ and $s(Z)\le2D$. The excess over $Z$ has coefficient at most $-27D$ from entry at most $Dl$, and thus peak at most $3bDl<K/b$ by ExplicitCeilings. This proves the bound by a first crossing, using $1.02K<b^{v+j}-1$. At clocks $T+i$, $i=0,1$, a continuing deficit satisfies
$$
                  r'\le F(r)-K+1-B-c+s(i).
$$
Since $s(r)\le K/4$ for $r\le1.02K$ and $j\ge b^2$, return occurs in at most two steps. It restores (7) since $W>2B$. All heights are positive during this repair. The logarithmic error follows from $u\le1+K/B$ and $b^j\le T$. If $Y<Y_*$, the separation is at least $b^{v+j}$, so recovery has finished before $T_*$. A loss before the first hit can watch only a level below $Y_*$. This proves the claims concerning (7).

## 4. Starting near the origin in the signed chart

Here we detail the changes to [BoostedShift, Sections 1–2](BoostedShift.md). Before the hit it suffices to get
$$
                    x(t)\ge Bt-O_b(n)\qquad (S/2\le t\le S).        \tag{9}
$$
On any nonnegative portion at $t\ge U$ for a power $U$, removing $U$ in time gives lower coefficient $A-1$ by subadditivity. Hence Section 3 applies with clock $t-U$, starting whenever the state is at least $B(t-U)-W$. Once attached, the error from $B(t-U)$ is at most $C_b n$ through $S$ before a hit, with no negative steps.

Choose a fixed integer $l\ge2$ such that $A+Dl-2$ is sufficient for [FastStride, Section 3](FastStride.md) at speed $b^2B$. Put $U_0=S/b^{l+3}$ and require $\epsilon_b L\le U_0$. For a negative start add $U_0$ to the state until return to the nonnegative side. The lower coefficient is $A+D(n-\log_b U_0)-1$ by complementation. Section 3 guarantees a return by time $U_0$, without leaving the chart. For a fresh fall below zero before $U_0$, the initial deficit $r=-1-x$ is at most $D\log_b U_0+O_b(1)$. It satisfies
$$
         r'\le F(r)+1-A-D(n-\log_b U_0)-s(U_0-1-t).
$$
By [AnyStride, (2)](AnyStride.md) this keeps $r\le D\log_b U_0+o_b(n)$ through $U_0$. At $U_0$ a remaining deficit decreases by $Dn-O_b(\log n)$ on each of the next two inputs as long as needed. This validates the signed chart and gives the start with shift $U_0$ by clock $U_0+2$.

Use shifts $U_j=U_0/b^j$ down to the least power at least $C'_b n$, with $C'_b$ sufficiently large relative to $C_b,D$. For each change from $U=U_j$ to $U/b$ put $I=b^l(U_0+\cdots+U_j)$. Then $x(I)\ge Y=B(I-2U)$, and all changes finish before $S/2$. For $0\le w<2BU$ and $0\le i<U/b$,
$$
      s(Y+w)=s(I)+Dl-2+s(w),\qquad s(I+i)=s(I)+s(i).
$$
Indeed $I/U$ ends in one followed by $l$ zeros. The excess over $Y$ up to reaching $BI$ therefore has coefficient $A+Dl-2$. FastStride gives this crossing by $I+U/b$, since $b^2 B(U/b)>2BU$ with a linear margin. An initial state already above $BI$ suffices as well.

For a fall below $BI$ before that time, the deficit $r=BI-1-x$ starts at most at $D\log_b U+O_b(1)$ since the input was within $O_b(n)$ of this pivot. Put $k'=\nu_b(BI)=\log_b U+l+v$. While below it at $I+i$, $i<U/b$, we have
$$
 r'=F(r)+1-A-Dk'+s(i)
    =F(r)+1-A-D(l+v+1)-s(U/b-1-i).
$$
The same reverse estimate gives $r\le D\log_b U+o_b(\log U)$, within the digit range. At $i=U/b$ the first formula, then the same formula at $i=U/b+1$ if necessary, gives return by two further steps. Here $k'\to\infty$ uniformly over the changes. All these digit uses hold by first crossing, since the pivot has order $k'$ and $U\ge C'_b n$. At the returned position the new shifted lower line can start by (7). This proves (9).

## 5. A bounded final deficit

Suppose there is no hit of $L$. In the last half of the time interval the path is positive by (9). Use first $I'=(b-2)S/b$ and the pivot $BI'$. A deficit $O_b(n)$ at $I'$ recovers in a bounded number of clocks. On a continuing deficit below $BI'$ at a fixed local clock $i$ the decrement is $D(n-1)-O_b(\log n)$ or greater, since the pivot has order $n-1$. Choose a sufficiently large **fixed** power $U$ beyond this recovery time. At $I'+U$ a fresh fall still in progress has bounded deficit, since the loss in one step in this bounded clock interval is bounded. Thus by $I'+U+2$ there is a start above or at $BI'$.

Apply (7) in the original coordinates with clock shifted by $U$. Its initial requirement holds since $2B<W$. At $I=(b-1)S/b$ either the position has already attained $BI$, or its deficit there is bounded independently of $n$. Indeed in the latter case an unfinished repair would watch a level $BT<BI$ with $T\ge I-U-2$. The order $\nu_b(T)$ is bounded since $I$ has order tending to infinity and $0<I-T\le U+2$. The repair bound of Section 3 is therefore bounded as well.

If $BI$ has been attained but lost, the fall on the last such occasion starts with deficit at most $D(n-1)+O_b(1)$ by the clock cost. Up to $I$ the deficit has the decreasing-clock upper coefficient $-A-vD$, by the two complements at $BI,I$. This uses only the last $L/b$ positions in space, by [AnyStride, (2)](AnyStride.md) and a first crossing. It gives deficit at most $D(n-1)+o_b(n)$ at $I$. In all cases the excess over $BI$ is nonnegative at $I$ or within two more clocks, by the same recovery calculation as at $I'$. From that input the matched prefixes give the ordinary rule at $A$ until the hit. Use (7) with target $L/b$ and local deadline $S/b$. This gives $L-1-x(S)\le W$ and finishes the proof. $\square$

The [integer and rational checks](verify_higher_band.py) include the two-weight inequalities, the barrier and the two matching identities. They use small instances of the identities. The passage conclusion uses the estimates at arbitrary orders in this note.
