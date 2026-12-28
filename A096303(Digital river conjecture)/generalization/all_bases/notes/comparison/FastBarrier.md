# A barrier two counts below the fast line

Let $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. Take a sufficiently large base and a nonzero stable doubling cycle modulo $D$ of length $\ell\ge b^{3/4}$. Use its representatives $0<d_i<D$ in forward order, with
$$
          d_{i+1}=2d_i-D\epsilon_i,\quad \epsilon_i\in\{0,1\},
                             \qquad l=\max_{\epsilon_i=0} d_i .
$$
Write $g$ for the first exact coefficient at speed $b$ on any of its minimal rotation orbits from [FastRecords](FastRecords.md). Thus $g/b\to1/2$ uniformly. The estimates below are for
$$
                  0.49b\le A\le0.56b,\qquad A\ge l+3 .             \tag{1}
$$

**Theorem (hand proof candidate).** At $A$ in (1), every exact nonnegative start at clock zero in the cycle reaches $bS$ by clock $S$, or stays nonnegative and has $x(S)\ge bS-2b$, for every sufficiently large power $S$ of $b$. The rule is
$$
             x(i+1)=F(x(i))+A-s(i),\qquad x(i)-i+A-1\equiv d_i\bmod D .
$$
In particular, if $g\ge l+3$, every such launch in its orbit at $g$ succeeds at speed $b$. Thus a counterexample in [PersistentFastLoss](../rivers/PersistentFastLoss.md) requires $g\le l+2$ on every orbit, since $G=O(1)$ there and [FastPhases, (1)](../rivers/FastPhases.md) applies.

The count barrier here reduces the margin in [TwoStates, Section 2](TwoStates.md) for this purpose. The control of a large carry must include the first two clocks following it.

## 1. A decreasing-clock bound

For $k\ge2$ put $K=Dk$. From a nonnegative floor $K$ take the upper recurrence
$$
                       v'\le F(v)-D-A-s(t)
$$
on any decreasing consecutive clock, allowing restarts at the floor or below. For $k\ge100$ the peak is at most $1.6K$.

To prove this take $j=\lceil\log_b K\rceil$, $W=b^{j-1}$ and choose a pivot $Y$ with
$$
                 K\le Y\le1.5 K,\qquad s(Y)\le0.85 b .
$$
Here $j\ge2$. If $K\le1.4W$ use $\lceil1.4 b\rceil W/b$. For $1.4W<K\le2W$ use $2W$. Otherwise round up to the next multiple of $W$, allowing equality, when its multiplier is at most $0.8b$, and use $bW$ if larger. These choices give the claimed bounds for large $b$.

A crossing into the excess over $Y$ enters at most at $D(j+1)$ and the upper coefficient there is at most $s(Y)-D-A<-0.60b$ by subadditivity. If $j\le6$ the ceiling $8b+\lfloor b/2\rfloor$ is invariant on the excess. Indeed below $8b$ use $F(x)\le 8b-1+D+7$, and in the remaining part the digit sum is at most $8+b/2$. The ceiling is below $0.1 K$ for $k\ge100$. For $j\ge7$, [SpeedB, Section 1](SpeedB.md) gives the bound $3bD(j+1)<0.1 K$. This proves the assertion. For $2\le k<100$ every $v\le K$ has $s(v)\le D+99<D+A$, so in this case the deficit can only decrease between restarts.

## 2. A visit above a carry

Suppose $x(i)\ge bi$ and we have not yet attained $bS$. If $\lfloor x(i)/b\rfloor=i$, then $x(i+1)\ge bi+A$. Otherwise use [SpeedB, Section 2](SpeedB.md). Let $k$ be the highest differing position, with units numbered zero. Let $B$ be the next multiple of $b^k$ strictly above $bi$, and $C=B/b$. We have
$$
        B\le x(i)<bS,\quad \nu_b(B)=k,\qquad
                   i=C-u,\quad u\ge1 .
$$
Write $x(i)=B+z$. The identities $s(x(i))=s(B)+s(z)$ and $s(i)=s(B)-1+D(k-1)-s(u-1)$ show that on a fall below $B$,
$$
              v=B-1-x(i+1)
                 =D(k-1)-2-A-F(z)-s(u-1).                          \tag{2}
$$
In particular such a fall requires $k\ge2$. Until clock $C$ or an earlier return, the reverse rule on $v$ is that of Section 1, with clock $C-1-t$ at input time $t<C$. The bounds there are below $b^k-1$ and ensure positivity of the actual position. A return at or before $C$ gives position at least the line there.

If still below $B$ at $C$, write $z_1=x(C+1)-B$. Then
$$
                  z_1=K+A-2-F(v(C)) .                              \tag{3}
$$
For $k<100$, (2) and Section 1 give $z_1\ge2A-99>0$. For $k\ge100$ any digit sum up to $1.6 K+1$ is at most $0.05 K$ for large $b$, by $1.6Dk+1\le b^{\lfloor k/20\rfloor}$ on this range. If $z_1<0$, the new deficit is below $0.65K$. At clock $C+1$ the next step gives
$$
                 x(C+2)-B=K+A-3-F(-1-z_1)\ge0.30K .
$$
This is above $2b$. Both recovery clocks fit before $S$, since $bS-B\ge b^k$.

## 3. The count

Write
$$
     x(i)=bi+b-A+d_i+D m_i,\qquad k_i=\lfloor(b-A+d_i-m_i)/b\rfloor .
$$
While below the line and $m_i\ge-2$ we have $m_i=-2$ or $-1$, $k_i\le\epsilon_i$ by (1), and $i+m_i+k_i\le i$. Therefore [TwoStates, (5)](TwoStates.md) gives $m_{i+1}\ge m_i$. At clock zero the initial count is at least $-1$. From above the line the same-quotient case of Section 2 gives $m_{i+1}\ge-2$ since $x(i+1)\ge bi+A$ and $2A-d_{i+1}+b-3>0$. A fall in Section 2 allows a temporary lower count. The return at or before $C$, or by $C+2$ if $z_1<0$, restores the line. If $z_1\ge0$ then $x(C+1)\ge B$ gives $m_{C+1}\ge-2$ directly, since $d_{C+1}-A+3<b$.

Induction gives $m_i\ge-2$ except during the indicated recoveries. The few initial inputs without a positive lower bound from this count are positive after the first step because $A$ is large. At the target time the count bound is available in case of a miss and gives the theorem. For a fixed input at $g$ this supplies a record at every sufficiently large order, hence success by FastRecords. $\square$

The only problematic ordinary low phase for the same proof at $A=l+2$ and count $-2$ is $d_i=l$. A large-carry recovery can return precisely to count $-2$ at the first clock. We do not raise the lower barrier by one in that case.

The [checks](verify_fast_barrier.py) test the count, signed recovery, coefficients and the two deficit ceilings. The exclusion of lower coefficients uses a different argument in [LastLowBit](LastLowBit.md).
