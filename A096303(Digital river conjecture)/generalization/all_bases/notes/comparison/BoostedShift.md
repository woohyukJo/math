# Removing a delay at speed $b$ and counting the next records

Let $b$ be sufficiently large, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$, and use a stable nonzero cycle modulo $D$ with full ordered upper threshold $a_0$ and raised coefficient $C$ as in [RaisedCoefficient](../rivers/RaisedCoefficient.md). Let $a_0\le c\le C-2$. Write
$$
 B=b^n,\qquad R=B/b,\qquad a=c+2,\qquad A=D+c+1 .
$$
In particular $|c|\le b/5$ and $C-a_0=o(b)$ uniformly. At a regular cut of order $n+1$ use the exact signed comparison
$$
 z'=\begin{cases}
       F(z)+a-s(t),&z\ge0,\\
       z+D(n+1)-1-s(-1-z)+a-s(t),&z<0 ,
     \end{cases}
 \qquad z-t+a-1\equiv 2^t p\pmod D . \tag{1}
$$
Here $p$ belongs to the specified cycle, $t$ starts at zero and increases by one. We only need the chart $-bB\le z<bB$.

**Theorem.** There exist $\epsilon_b>0$ and a finite integer $p_b$ such that from **all** starts
$$
                         |z(0)+B|\le\epsilon_b B \tag{2}
$$
the number of different positions at clock $R$ is $O_b((1+\log n)^{p_b})$. The signed chart remains valid through this clock. Consequently the same bound holds for the different records obtained by continuing to a first hit of $bB$ or to clock $bB$, on the inputs for which that continuation is valid.

In the application a miss at the lower coefficient has been moved back by one cell of length $B$ at the higher coefficient. It is important that the order of the carry in (1) is $n+1$. Two features of this extra digit will be used. It gives a speed-$b$ comparison until the position first reaches zero and a reverse comparison with a large negative coefficient near clock $R$.

## 1. A shift for a speed-$b$ comparison

Set $y=z+B$. Until a first hit of $y=B$, on $-B\le y<B$ the rule becomes
$$
 y'=\begin{cases}
 F(y)+A-s(t),& y\ge0,\\
 y+Dn-1-s(-1-y)+A-s(t),& y<0 .
 \end{cases} \tag{3}
$$
Indeed on the first branch $s(B-1-y)=Dn-s(y)$ and on the second $s(B-1-y)=1+s(-1-y)$.

We first record the following consequence of [SpeedB, Section 2](SpeedB.md). On a nonnegative portion of (3), for any power $U$ and $t\ge U$ one has
$$
                      y'\ge F(y)+A-1-s(t-U).
$$
Suppose at some time $t_0\ge U$ we have $y(t_0)\ge b(t_0-U)-2b$ with $y(t_0)\ge0$. Then for $t_0\le t\le R$, through a first hit of $B$,
$$
                  y(t)\ge b(t-U)-C_1 n . \tag{4}
$$
There is no intervening negative step. Here and below constants such as $C_1$ may depend on $b$. To check this extension of the start condition, the barrier (3) of SpeedB is valid at $t_0-U$, since $\rho\le b/2$ there and $A-1\ge\lceil b/2\rceil+8$. Beyond the first eight local clocks the barrier itself is positive. On any interval during a loss of the barrier at digit $k\ge8$, the proof there gives deficit at most $3Dk$ below the watched level, up to its clock and the next six steps if needed. Thus the lag relative to the line is at most $3Dk+6b$ on this interval, and the state stays positive. Here $k\le n$ on the inputs before the hit. This proves (4) also for a portion stopped inside such an interval. No phase assumption is needed in this step.

Choose a fixed $m\ge2$ so large that
$$
                A+Dm-2\ge b^3+C_b\log(2+b^3),
$$
where $C_b$ is the constant of [FastStride](FastStride.md). Put $U_0=R/b^{m+3}$ and take $\epsilon_b=b^{-m-4}$, so that $|y(0)|\le U_0$. All powers used below are integral for sufficiently large $n$ at the fixed base.

If $y(0)<0$, on adding $U_0$ to the state in (3) we have the ordinary comparison at $A+D(n-\log_b U_0)-1$ until $y\ge0$. Indeed $s(-1-y)=D\log_b U_0-s(y+U_0)$ on this interval. SpeedB, part 1, forces this by $U_0/b+1$ and prevents a fall below $-U_0$. From a nonnegative input any fresh fall to a negative value before $U_0$ has deficit $r=-1-y\le D\log_b U_0+O_b(1)$. On this side
$$
 r'=F(r)+1-A-D(n-\log_b U_0)-s(U_0-1-t) .
$$
Hence [AnyStride, (2)](AnyStride.md) gives $r\le D\log_b U_0+o(n)$ through clock $U_0$. At $U_0$ and $U_0+1$ the negative rule decreases this deficit by $Dn-O_b(\log n)$ until a return. Thus at $t_0=U_0+i$, $0\le i\le2$, (4) can be started with shift $U_0$, unless the hit has already occurred.

## 2. Repeatedly shortening the shift

Use $U_j=U_0/b^j$ down to the least power $U_*$ of $b$ at least $C_2 n$, where $C_2$ is a sufficiently large fixed constant. In particular $U_*=O_b(n)$. For every shift before the last put
$$
                 I_j=b^m(U_0+\cdots+U_j).
$$
All changes are complete before $R/2$. At $I=I_j$ let $U=U_j$, $v=\log_b U$. Suppose the preceding stage has established (4) with shift $U$, and there has been no hit. Then
$$
                       y(I)\ge L_0=b(I-2U).
$$
Indeed $C_2$ can be taken larger than $C_1+10D$. The shift changes are in chronological order, with $I_j-I_{j-1}=b^m U_j$.

The integer $I/U$ ends with a one followed by $m$ zero digits. Thus for $0\le w<2bU$, $0\le i<U/b$,
$$
 s(L_0+w)=s(I)+Dm-2+s(w),\qquad
 s(I+i)=s(I)+s(i).
$$
There is no carry from the low part, since the last digit of $L_0/(bU)$ is $b-2$. On the excess over $L_0$ the coefficient is therefore $A+Dm-2$ up to $bI$. Use stride $b^3$ by writing $s(i)=s(b^3i)$. FastStride from clock zero gives a hit of $bI$ by $I+U/b$, since $b^3 U/b-O_b(1+\log U)>2bU$. This includes a state already that high at $I$.

After reaching $bI$ we may have fallen below it again. Its order is $k=v+m+1$. On a fall before $I+U/b$, the input differs from $bI$ by $O_b(n)$ at most, since a step on the positive side of (3) loses at most $Dn+|A|$. Thus $s(y)=s(I)+s(y-bI)$ on that input. This digit check is valid by enlarging $C_2$. The new deficit $r=bI-1-y$ is at most $D(v-1)+O_b(1)$, and on a continuing negative side at $I+i$,
$$
 r'=F(r)+1-A-Dk+s(i)
    =F(r)+1-A-D(m+2)-s(U/b-1-i) . \tag{5}
$$
The last equality is for $0\le i<U/b$. AnyStride gives $r\le Dv+o(v)$ through $I+U/b$. This is well below $b^k$, validating the formulas. At $i=U/b,U/b+1$ the first expression in (5) gives recovery within two further steps since the decrement until recovery is $Dk-O_b(1+\log v)$. The estimates are uniform in the stages because $\min v\to\infty$. They apply afresh on every new fall before $I+U/b$.

At the first nonnegative excess at $I+U/b+i$, $0\le i\le2$, the hypothesis of (4) holds with shift $U/b$. This completes the change. If a hit of $B$ occurs anywhere in the argument, stop this part at that hit. Otherwise on the last half of the clock range we have proved
$$
                           y(t)\ge bt-C_3 n \qquad(R/2\le t\le R). \tag{6}
$$
More precisely this holds while the first hit is still pending. All the estimates remain valid up to a putative first departure from the indicated charts and preclude it.

## 3. Positions after the hit

There is an absolute $\gamma>0$ such that no first hit of $B$ occurs before $\gamma R$. On a nonnegative portion of (3) ending at the first hit, the entry is at most $U_0+Dn+O_b(1)$. The uniform bound (9) of [ExactLiftOneMore](ExactLiftOneMore.md) gives
$$
                    B\le C_4(1+U_0+Dn+b t)
$$
with $C_4$ absolute. The same bound holds on increasing clocks, as its proof only sums their weights. This proves the claim after increasing the base cutoff.

After that hit, on each of the $R/b$-cells of index $i\ge\lfloor\gamma b\rfloor$ before $R$ the coefficient on $z\ge0$ in (1) is $a-i<a_0$ for large $b$. The phase after clock translation is still in the prescribed stable cycle. Every new crossing has size $O_b(n)$. The linear bound below the threshold in [GrowthEquivalence](GrowthEquivalence.md) and induction over at most $b$ cells give $z=O_b(n)$ on every positive portion. On $z<0$ write $r=-1-z$. Its continuing equation is
$$
                         r'=F(r)-2D-c-1-s(R-1-t) . \tag{7}
$$
Fresh deficits are at most $Dn+O_b(1)$, so AnyStride gives $r=O_b(n)$. These bounds verify the signed chart after a first hit.

Combining this with (6), we have for a constant $C_5$ independent of the choices in the following section,
$$
             -C_5 n\le r(t)\le b(R-t)+C_5 n,\qquad R/2\le t\le R, \tag{8}
$$
where $r=-1-z$ may now have either sign. In particular there is no earlier hit of $bB$ in (1).

## 4. Two short words at the end

We adapt [SecondaryCompression](../rivers/SecondaryCompression.md) to the signed rule (1). The input allowance in (8) is larger than a fixed small multiple of $n$ on the words we use. The choice of their first clock is important.

Take fixed positive integers $g,f$, set
$$
 k=\lfloor\log_b(n/b^g)\rfloor,\quad T=b^k,\quad
 l=g+f,\quad L=b^l,\quad I=R-LT .
$$
First choose $f$ with $b^{f-1}>10(C_5+D+2)$. Thus $b^g T\le n<b^{g+1}T$ and $LT>10(C_5+D+2)n$. Take $g$ sufficiently large after $f$. The two words have inputs $t=I+\epsilon T+i$, $\epsilon=0,1$, $0\le i<T$. On $r\ge0$ equation (7) reads
$$
 r'=F(r)-A_\epsilon-s(T-1-i),\qquad
                   A_\epsilon=2D+c+1+Dl-\epsilon . \tag{9}
$$
Indeed $s(L-1-\epsilon)=Dl-\epsilon$.

On $r<0$ we have $z\ge0$. In these two words and any fixed number of immediately preceding steps, $s(t)=Dn-O_b(1+k)$ by complementation. Hence the change in $z$ while the input is nonnegative is $-Dn+O_b(1+k)$ by (8). On $r\ge0$ a change in $r$ is only $O_b(1+k)$ by (7). Looking back a fixed number of steps greater than $2C_5/D+5$ shows that $r(I)$, if negative, has magnitude $O_b(1+k)$. This also holds on every fresh crossing into $r<0$ within the words. The next output is then
$$
                         r'=Dn+O_b(1+k). \tag{10}
$$

After (10) one has $r>T$ for the rest of the two words. In fact by (8) $r<(b+1)LT$ throughout. Put $W=b^{l+2}T$. While $r\ge0$ the variable $w=W-1-r$ follows
$$
                    w'=F(w)+(c+1-\epsilon)-s(i)
$$
by (9). On any partial word the increase in $w$ is $O_b((1+l)T)$ by [LinearComparison, (3)](LinearComparison.md), using $w\le W$ initially and monotonicity of $u\log(2+W/u)$ in $u$. The implied constant is independent of $g$. Choose $g$ so that twice this upper allowance is less than $Dn/2$ and $T<Dn/4$. This proves the claim by first crossing.

For a word starting with $jT\le r<(j+1)T$, $j\ge0$, use $v=(j+1)T-1-r$ up to its first hit of $T$. By (9)
$$
                         v'=F(v)+A_\epsilon-s(j)-s(i).
$$
Here $j<(b+1)L$, so $s(j)\le D(l+1)$ by splitting at $b^l$. Thus $A_\epsilon-s(j)\ge D+c\ge\lceil b/2\rceil+8$. By SpeedB the state cannot leave through the other end, and $r<jT$ is reached by $T/b+1<T$.

When $j\ge1$, record the first clock at or after this crossing with $s(i)\le p_0=A_0+27D$ (here $A_0$ means $A_\epsilon$ at $\epsilon=0$), or the endpoint of the word. Up to that record $|r-jT|=O_b(1+k)$. To see it, at a sign change about $jT$ the new distance is of this order by (9). On $r\ge jT$ the excess satisfies a reverse upper comparison at coefficient $s(j)-A_\epsilon$, and AnyStride applies. On $r<jT$ the variable $jT-1-r$ obeys the ordinary comparison at $A_\epsilon-s(j-1)$. On the intervening open gap between marked clocks write $s(i)=p_0+s(i-i_*)$ with $i_*$ the preceding mark, by [SparseClocks, Section 2](../rivers/SparseClocks.md). The resulting coefficient is at most $-27D$, so [ExplicitCeilings](../rivers/ExplicitCeilings.md) bounds this distance as well. This argument up to a first failure of the two adjacent cells excludes that failure. The number of marks is at most $\binom{k+p_0}{p_0}$ and each recorded time and value fixes the future.

If the first word begins in $j=0$, its crossing below zero is followed by (10) by the beginning of the second word. An initially negative $r$ gives the same return. Hence all inputs not already counted begin the second word in a positive cell and the preceding count applies. There are only a fixed number of cells and the two word indices to consider. This proves the theorem with $p_b=p_0+1$. $\square$

The [finite checks](verify_boosted_shift.py) compare these local equations directly, including at negative inputs and the successive shift changes. No value of the asymptotic cutoff is inferred from the tests.
