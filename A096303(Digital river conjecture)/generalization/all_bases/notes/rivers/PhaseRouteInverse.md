# A digit-sum obstruction to equal leads

Let $b$ be sufficiently large, $D=b-1$ and $s=s_b$. Consider the unit-clock rule
$$
                   x(i+1)=x(i)+s(x(i))+A-s(i),\qquad |A|\le b/5.
$$
The comparison phase $x(i)-i+A-1\bmod D$ doubles on every step. Use a nonzero stable doubling cycle $\mathcal P$ of period $\ell$, identified with representatives in $(0,D)$. A table of early hits of $P=b^h$ supplies one record per deadline phase, with
$$
                  x(P-\tau)=P+w,\qquad \tau\ge1,\qquad w\ge0.
$$
We assume the hits are first hits with at least $4b$ preceding nonnegative inputs, and that the deadline phases are the forward extensions of the phases at the hits. In the application the paths have stable phases throughout the last $4b$ inputs, as we assume here. There is no upper bound on $\tau$ other than the available time.

Suppose the leads $\tau$ are all equal. Put
$$
       R=A+s(\tau)-1,\qquad x_0=\tau\bmod b,\qquad n=b-x_0 .
$$

**Theorem.** At all sufficiently large bases, uniformly over nonzero stable cycles, equal leads require
$$
                          R\ge D\quad\text{or}\quad s(\tau)\ge D.    \tag{1}
$$
More precisely, any exception to $R\ge D$ requires that the cycle consist of
$$
   d_j=D-2^j M,\qquad 0\le j<\ell,\qquad
         M=D/(2^\ell-1)\in\mathbb Z,\qquad R=D-M .                 \tag{2}
$$
For period two, write $D=3M$. The following stronger necessary conditions hold regardless of $s(\tau)$.
$$
 \boxed{\quad
       R>\tfrac{11}{6}D-2,\qquad
       R\ge\min\{2D,\ 5M+\lfloor n/2\rfloor\}.
 \quad}                                                            \tag{3}
$$
For example, if $\tau\bmod b\le M+1$, the second bound gives $R\ge2D$. The proof of (3) uses the missing integer in a strictly increasing inverse rule twice in succession.

For the cycle of length two, a violation of (3) by **either** record at even one of the coefficients $A=C,\ldots,C+S$ of [SimultaneousCoverage](SimultaneousCoverage.md) implies one permanent class at every drift. Indeed equal leads would force (3), and unequal leads suffice by [LeadGraph](LeadGraph.md). These coefficients satisfy the size bound on $A$ and the high-power witnesses have the required preceding clocks by [RankIntervals](RankIntervals.md). This is a test for ruling out common leads. We do not know that one of these records must violate it.

## 1. The inverse rule

On each path put $z_0=-1-w$ and
$$
      z_t=P-1-x(P-\tau-t),\qquad
      \gamma_t=\frac{s(\tau)+t-1-s(\tau+t-1)}D\qquad(t\ge1).
$$
For the indices used here $0\le z_t<P$, since the hit is the first and the preceding inputs are nonnegative. Complementing the two arguments of the digit sums gives
$$
           F(z_t)=z_{t-1}+R+t-D\gamma_t,\qquad F(z)=z+s(z).          \tag{4}
$$
Let $d_t$ denote the phase at that preceding input, and $\epsilon_t=\lfloor2d_t/D\rfloor$. Thus $d_{t-1}=2d_t-D\epsilon_t$. At each fixed $t$ these phases range over the whole cycle because the lead is common. Write
$$
           z_t=R+t-1-d_t+D c_t,\qquad u_t=t-1-c_t .
$$
For $z_t<b^2$ we have $F(z_t)=2z_t-D\lfloor z_t/b\rfloor$. Substitution into (4) gives, for $t\ge2$,
$$
 u_t+\left\lfloor\frac{R-d_t+u_t}{b}\right\rfloor
                    =u_{t-1}+1+\gamma_t-\epsilon_t .               \tag{5}
$$
The function $u\mapsto u+\lfloor(u+C)/b\rfloor$ is strictly increasing on the integers. At $u=b-C$ its value jumps from $b-C-1$ to $b-C+1$, omitting $b-C$. The same rule applies at the other changes of the floor. The quantity $\gamma_t$ is zero for $1\le t\le n$. At $t=n+1$ it increases by $\nu_b(\tau+n)$, the number of whole factors of $b$, and at each further clock carry $b$ steps later it increases by the corresponding valuation.

## 2. The first two omitted values

Suppose $R<D$. From $F(z_1)=R-w\le R$ we have $z_1\le R/2$. In particular $R\ge0$, and the phase $d_1=R-z_1$ as an integer lies in $[R/2,R]$. If $d$ is the least phase, then $d<D/2$, since a cycle entirely in the upper half would strictly decrease under doubling. Now $2d$ is in the cycle, so $R\ge2d\ge R$. Every phase below $D/2$ must equal $d$ by the same argument. All other phases descend from $2d$ by the rule $y\mapsto 2y-D$ until returning to $d$. This proves (2) and also gives $c_1=u_1=0$ on every path. In particular $2^\ell-1\le D$, hence $\ell\le\log_2 b$ even though no bound on the original period was assumed.

Suppose in addition $s(\tau)<D$. The digit above the units place of $\tau$ cannot be maximal. Thus $\gamma_t=1$ for $n<t\le n+b$. In (5), use indices $j$ of (2). The index decreases by one modulo $\ell$ at each backward step. The only low phase, with $\epsilon=0$, is $j=\ell-1$. The first positive floor changes occur at
$$
        L_j=b-R+d_j=b-(2^j-1)M,\qquad
              L=L_{\ell-1}=2^{\ell-1}M+1 .
$$
Through clock $n$ the $u$ variables increase just at low phases, by one each time. Indeed they stay below $b/\ell+2<L$ for all sufficiently large bases. The gap has order $b$, since $L\ge b/2$ and for $\ell=2$ we have $L=2M+1$. For the path with index $j$ at clock $n$,
$$
                        u_n=\lfloor(n-1+j)/\ell\rfloor.
$$
Until reaching the first threshold, the next updates would add two at a low phase and one at every other phase. Thus the candidate values on low steps start at $u_n+j+2$ and increase by $\ell+1$. These initial candidates lie below $L$ and have distinct residues modulo $\ell+1$, since they increase strictly with $j$ and their total span is at most $\ell$.

If any candidate is exactly $L$, (5) has no solution there. Otherwise the first candidates above it are exactly $L+1,\ldots,L+\ell$. Their actual low outputs are $L,\ldots,L+\ell-1$. All steps now add one until the next threshold, at $L_{\ell-2}=L+2^{\ell-2}M$. The phase testing it occurs one step after each low step and every $\ell$ steps thereafter. Since the first low outputs after the change cover all residues modulo $\ell$, one path tests exactly the omitted value $L_{\ell-2}$. No other threshold can interfere. The first gap is at least $D/4$, and the following gap, if present in the list, is at least $D/8$. When $\ell=2$ the next change on the low phase after $L$ is at $L+b$. These gaps dominate all the $O(\ell)$ shifts.

The total number of steps after clock $n$ is at most
$$
                   \frac{\ell L}{\ell+1}+2^{\ell-2}M+O(\ell)<b .
$$
For $\ell=2$ the limiting ratio to $b$ is $7/9$, and for $\ell\ge3$ it is at most $6/7$. The use of $z_t<b^2$ in (5) is justified inductively. Before the first carry $c_t\le(1-1/\ell)b+2$, and afterwards $u_t$ increases by at least one on each path, so $c_t$ cannot increase. Thus the next right side of (4) is at most $(1-1/\ell)b^2+O(b)<b^2$, where $\ell\le\log_2 b$ suffices. This gives the needed bound before using (5) and proves (1).

## 3. Two phases below the second multiple of $D$

Now take $\ell=2$, so $\mathcal P=\{M,2M\}$. If $R<D$, (2) would give $R=2M$ and $s(\tau)=2M+1-A<D$, contradicting (1). Assume henceforth $D\le R<2D$.

The least nonnegative residues $y=(R-d_1)\bmod D$ must satisfy $2y\le R$. Indeed $z_1<b^2$ and $s(z_1)\equiv y\bmod D$, so $F(z_1)\ge2y$. Writing $R=D+a$ with $0\le a<D$, this excludes $a<M$ by $d_1=M$. For $M\le a<2M$, the test at $d_1=2M$ gives $a=M$. Thus the only possibilities are
$$
                 R=4M\qquad\text{or}\qquad
                    R=5M+r,\quad0\le r<M.                          \tag{6}
$$

For $R=4M$, the two values of $z_1$ are $0,2M$, in the order $d_1=M,2M$. Adding $D$ to either would violate $F(z_1)\le R$. If $n=1$, on the first path $F(z_2)\le R+2-D=M+2$, although $z_2\equiv2M+1\bmod D$. If $n>1$, on the second path $F(z_2)=6M+2=2b$ and $z_2\equiv1\bmod D$. None of $1,b,2b-1$ gives this value for large $b$, and larger candidates exceed it. This excludes $4M$.

For $R=5M+r$ use $v_t=u_t+r-1$. Write $X,Y$ for the two current values of $v$, in order of **current** phase $M,2M$. They exchange paths at every step. Define
$$
 f(v)=\lfloor(v+M)/b\rfloor,\qquad g(v)=\lfloor v/b\rfloor,
                         \qquad L=b-M=2M+1 .
$$
Equation (5) for the two new values becomes
$$
       X'+f(X')=Y+\delta,\qquad Y'+g(Y')=X+\delta-1,
                             \qquad\delta=\gamma_t .                \tag{7}
$$
Subtracting $k b$ from all four values has the effect of replacing $\delta$ by $\delta-k$.

At $t=1$ we have $(X,Y)=(r,r)$ or $(r,r-1)$ if $r\ge1$, and $(0,0)$ or $(-1,0)$ if $r=0$. Indeed the possible first deficits are $M+r$ on the low phase with the extra possibility $4M$ at $r=0$, and $r$ on the high phase with the extra possibility $3M+r$ for $r>0$. This follows from (4) and $F(z_1)\le R$.

For $r\ge1$ and $\delta=0$, while $X\ge1$ the update is $(X',Y')=(Y,X-1)$ with $0\le X-Y\le1$ preserved. At $(0,0)$ the high equation omits $-1$. Since the sum decreases by one, $n\le2r+1$. For $r=0$ the extra pair goes to $(0,-1)$ if there is a second step before the carry, and cannot take a third. Thus $n\le2$. These steps require (5) only through the proposed failing input. Indeed at $1\le t\le2r+1$ with $r\ge1$, the prior successful steps give $c_t=t+r-2-v_t\le3r-1\le3M-4$. Thus $z_t\le 7M-3+3M(3M-4)$ and even $z_t+R+t+1<b^2$. By (4) the next input therefore fits (5). For $r=0$ the first three inputs have size $O(b)$ directly from (4). This proves the second inequality in (3) once the lower bound of Section 5 excludes $r=0$.

## 4. Two update patterns

We record two facts about (7), assuming that the indicated updates must all exist. Call $X,Y$ ordered if $0\le X-Y\le1$.

**First pattern.** At $\delta=2$, an ordered pair with $0\le Y\le X\le L-1$ fails within
$$
                              2L/3+M+5
$$
steps. While $Y\le L-3$ the update is $(Y+2,X+1)$, preserving order and increasing the sum by three. At $Y=L-2$ the low equation omits $L$. If this obstruction is avoided, both values reach $L-1$ simultaneously, since the previous update gives $X'\le L-1$. The pair then increases together by one per step, reaching $(b-1,b-1)$. At the next step the high equation omits $b$. Reaching $L-1$ or failing at the low threshold costs at most $2L/3+3$ steps. Every successful step increases the value on each individual path by at least one.

**Second pattern.** Start an interval of $b$ updates with $\delta=3$ from an ordered pair satisfying
$$
                \lfloor b/2\rfloor-1\le Y\le X\le L-1 .
$$
Follow it by $b$ updates at $\delta=4$. These two intervals cannot both be completed. Every step up to the obstruction again increases each individual value by at least one.

To prove this, while $X\le b-3$ we have $Y'=X+2$. The low update is $X'=Y+3$ for $Y\le L-4$, is impossible at $Y=L-3$, and gives $X'=Y+2$ above it in this range. The difference remains in $\{-1,0,1\}$. Indeed it changes to one minus itself before the low change and to its negative afterwards. Once $Y\ge L-2$ the latter rule persists until the high change, since $Y'=X+2\ge Y+1$.

At the first $X\ge b-2$, the previous step gives $Y\le b-1$. The value $X=b-2$ makes the high step impossible. Otherwise $b-1\le X\le b$, $b-2\le Y\le b-1$ and the pair is ordered. The next pair is $(Y+2,X+1)$, ordered and in $[b,b+1]$. Getting here took at most $3M/4+4$ steps, since both paths increased by at least two until the last step.

Subtract $b$ from the pair. The remaining updates in the first interval now have $\delta=2$. If they succeed, the first pattern shows the two resulting values are equal in $[L,b-1]$, since more than $2L/3+4$ steps remain. On entering the second interval subtract another $b$. We again have $\delta=2$, now at equal values in $[-M,-1]$. While they are at most $-3$, both increase by two. At $-2$ the high equation omits $-1$, and from $-1$ the new pair is $(1,0)$. This takes at most $M/2+1$ steps. The first pattern now gives the obstruction within this interval, since $M/2+1+2L/3+M+5<b$ for large $M$.

## 5. The lower bound in (3)

Suppose $0\le r\le M/2-2$. Section 3 gives $n\le M-3$ (use $n\le2r+1$ for $r\ge1$ and $n\le2$ otherwise). The units digit of $\tau$ is at least $2M+4$. The digit sum $s(\tau)=R+1-A\le5.5M+1+b/5$ therefore precludes two maximal digits immediately above the units digit, and also precludes digits $D-1,D$ there in order of increasing significance. It follows that the first increase of $\gamma$ is by one or two. If by one, the next increase is by one or two as well. If that next increase is by two the following one is by one.

Except for the two exceptional pairs at $r=0$ described momentarily, the pair at clock $n$ is ordered and nonnegative with $X\le r$. If the first increase is by two, the first pattern applies immediately. If it is by one, take the next $b$ steps with $\delta=1$. They give $(X',Y')=(Y+1,X)$ throughout, preserving order, since $X\le r+\lceil b/2\rceil<L-1$. They leave an ordered pair in $[\lfloor b/2\rfloor-1,L-1]$. Now $\delta=2$ for the next $b$ steps or $\delta=3$ followed by $\delta=4$, each for $b$ steps. The first or second pattern rules this out.

For the exceptional pair $(-1,0)$ at clock $n=1$, $\delta=1$ gives the omitted high value $-1$. At $\delta=2$ it would give $X'=2$, hence $c_2=-2$ on the low phase and $z_2<0$. For $(0,-1)$ at clock $n=2$, the next pair is $(0,0)$ if $\delta=1$ and $(1,1)$ if $\delta=2$. In the former case there are $b-1$ remaining steps at $\delta=1$, sufficient for the asserted lower endpoint. In the latter case $b-1$ steps suffice for the first pattern.

For validity of the inverse calculation, up to clock $n$ we have $c_t\le n+r-2$ for $r\ge1$. During the $\delta=1$ interval this rises by at most $\lceil b/2\rceil$, and during the patterns it cannot rise, by the per-path increments proved above. Thus
$$
                      c_t\le M-3+M/2-2-2+\lceil b/2\rceil\le3M-6.
$$
For $r=0$ the bound follows from $n\le2$ and at most one additional initial step in the exceptional pairs. Let $0\le j\le3$ be the smallest nonnegative integer with $t\le n+jb$. Then $\gamma_{t+1}\ge j$ and the next right-hand side in (4) is at most
$$
 \begin{aligned}
 z_t+R+t+1-D\gamma_{t+1}
       &\le 2R+2t-M+D(3M-6-j)\\
       &\le 11M-4+2(M-3+jb)-M+3M(3M-6-j)\\
       &\le 9M^2+3M-4<b^2.
 \end{aligned}
$$
This verifies the use of (5) inductively. The contradiction proves the first bound of (3). $\square$

The [integer checks](verify_phase_route_inverse.py) test (4) and (5), the first two omitted values on one-low cycles, and both patterns in (7). The asymptotic claims use the hand argument.
