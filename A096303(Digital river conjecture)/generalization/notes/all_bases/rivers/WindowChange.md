# A controlled change in digit sum on a time interval

Fix $b\ge2$, $D=b-1$ and $s=s_b$. In [PowerDrift](PowerDrift.md) we need to change $s(iZ)$ by a prescribed multiple of $D$ on an interval of successive multipliers $i$ just after a large power of $b$. We allow a sparse set of earlier changes. This avoids a separate digit string for every multiplier.

## 1. Subtracting a digit sum

Let $N=b^L$ with $L$ a large integer. For $0\le W<N^5$ put
$$
 \widehat W=N^8-1-N^2 W .
$$
For $1\le i<2N$ we have
$$
 s(i\widehat W)=8DL-s(iW). \tag{1}
$$
Indeed $i\widehat W=(i-1)N^8+N^8-1-(N^2iW+i-1)$, with the last parenthesis below $N^8$ and $i-1<N^2$. Complementation gives (1). Each of $iW,i\widehat W$ fits into $10L$ places. We may therefore use direct and complementary slots together, with a fixed baseline contribution from each complementary slot.

## 2. A prescribed interval

**Lemma.** Let $1\le S\le L^3$ and $0\le a\le\lfloor L/4\rfloor$ be integers. Put
$$
 R=N^3,\qquad B=b^{\lfloor L/3\rfloor},\qquad Q=N/B .
$$
There is a nonnegative integer $W$ using four slots of $10L$ places, such that all $iW$ for $1\le i\le N+L^3$ fit these same slots. Write
$$
 s(iW)=16DL+E_i .
$$
Then $E_i=O_b(L)$ throughout and
$$
 \begin{aligned}
 E_{N+j}&=Da\,{\bf1}_{j\le S} &&(1\le j\le L^3),\\
 E_i&=0 &&(1\le i\le N,\ i\bmod Q\notin[1,S]).
 \end{aligned} \tag{2}
$$
In particular $E_i=0$ for $N-Q+S<i\le N$.

**Proof.** Define
$$
 h=BN^2-1,\qquad l=BN^2-SBN,\qquad
 \Delta_i(v)=s(i(h+v R))-s(i(l+v R)).
$$
Take the four slots, in any fixed order, to be
$$
 h+R,\qquad \widehat{l+R},\qquad l+b^a R,\qquad
 \widehat{h+b^a R}.
$$
All arguments of the complement and all direct entries are below $N^5$. By (1) we obtain $E_i=\Delta_i(1)-\Delta_i(b^a)$. Each individual digit sum is $O_b(L)$.

The two unshifted quotients that determine this difference are the floors of
$$
 \frac{ih}{R}=\frac iQ-\frac i{N^3},\qquad
 \frac{il}{R}=\frac iQ-\frac{iS}{NQ}. \tag{3}
$$
If the floors agree, the upper digits in either $\Delta_i(v)$ cancel and the lower digits do not depend on $v$. Thus $E_i=0$. For $i\le N$ a difference of floors requires a multiple of $Q$ strictly below $i$ and at least $i-iS/N$. This proves the second line of (2).

For $i=N+j$, $1\le j\le L^3$, the first floor is $B$. The second is
$$
 B+\left\lfloor\frac{j-S-jS/N}{Q}\right\rfloor
 =B-{\bf1}_{j\le S}.
$$
Here $0<jS/N<1$ for large $L$. Thus the end of the interval is included exactly at $j=S$. In the case of unequal floors the contribution above the cut $R$ in $\Delta_i(v)$ comes from incrementing $B-1+iv$ by one. Consequently
$$
 E_i=D\big(\nu_b(B+i b^a)-\nu_b(B+i)\big)=Da .
$$
Indeed $\nu_b(i)=\nu_b(j)\le3\log_b L$, and $\nu_b(i)+a<\lfloor L/3\rfloor$ for large $L$. Adding $B$ preserves both orders. This uses divisibility by powers of $b$ and works also for composite bases. $\square$

## 3. Several intervals

Concatenating a fixed number of the four-slot strings adds their $E_i$ without interaction. The baseline is independent of both $S$ and $a$. With all lengths at most $L^3$, at most $B L^3$ earlier multipliers $i\le N$ can have a nonzero total change and the final $Q-L^3$ of them have none. Thus the length of the undisturbed interval just before $N$ can exceed the total number of disturbed earlier multipliers by an exponential factor.
