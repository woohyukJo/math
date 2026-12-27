# Adding a cost on every long suffix with a linear number of digits

Fix $b\ge4$, $D=b-1$, $s=s_b$, $p=b^k$ and $N=b^p$. In an index list read from $N$ downwards we want to preserve an arbitrary short program below $p$. For a fixed constant $C>0$ let $E(j)=s(jU)-s(jV)$, where $U,V$ are nonnegative integers of at most $p/k^4$ digits and $D\mid E(1)$. We will prescribe a negative contribution for $j\ge p$ without changing any $E(j)$ for $1\le j<p$.

**Lemma.** For all sufficiently large $k$ there are positive multiples $Z,v$ of $D$ with $\gcd(Z,b)=1$ and
$$
                 \log_b Z+v=O_{b,C}(p)
$$
such that $T_j=s(jZ)-v$ agrees with $E(j)$ below $p$, has $|T_j|\le C_1 p$ up to $N$, and satisfies
$$
    \sum_{j=p}^{p+Y-1} T_j
          \le -C Y\big(p/k^4+\log_b(p+Y)\big)+C_1 p
                         \quad (1\le Y\le N-p+1).                  \tag{1}
$$
The constant $C_1$ does not depend on the short program. The endpoint error in (1) accommodates suffixes of just a few terms.

## 1. Counting overlaps

For $j\ge1$ define
$$
       g(j)=2s(j)-s((1+p)j).
$$
This is $D$ times the number of carries when adding $j$ to its shift by $k$ digits. It is nonnegative and vanishes for $j<p$. We have
$$
        \sum_{j=p}^{p+Y-1}g(j)
              \ge c_b Y(1+\log_b(1+Y/p))-O_b(1)                   \tag{2}
$$
with $c_b>0$.

Indeed for $Y\le p$, $j=p+r$, $0\le r<Y$, there is a carry at digit $k$ whenever $r\equiv D\bmod b$. This gives $D\lfloor Y/b\rfloor$. For $Y\ge p$ with $Y/p$ bounded use the first $p$ terms. For larger $Y$, put $l=\lfloor\log_b(p+Y)\rfloor$ and take the full range $0\le j<b^l$. Each position $k,\ldots,l-1$ has two distinct uniform input digits. They sum to at least $b$ with probability $D/(2b)$. Each such position forces a carry even without any incoming carry. Summing these counts gives (2) because $b^l>(p+Y)/b$ and all terms below $p$ vanish.

## 2. Packing the scales in one addition

For $k$ large use increasing integers
$$
       l_0=2k,\quad l_{i+1}=\min(2l_i,p)
$$
up to the first $l_s=p$. Write $A=p/k^4$. For a sufficiently large fixed $K$ depending on $b,C$ take
$$
         r_0=\lceil K A\rceil,\qquad
         r_i=\lceil K(1+A/l_i)\rceil\quad(1\le i\le s).
$$
Form a positive integer $M$ with a digit one in each of $r_i$ slots at scale $l_i$, all other digits zero. Order the slots from low to high by increasing scale. Start at position zero. At a new slot of scale $l_i$ take its position larger than the preceding one by $l_i+k+3$. This gives length
$$
    O_b\left(\sum_i r_i l_i\right)=O_{b,C}(p)
$$
by the geometric sum, since $s=O(\log p)$ and $A k=O(p)$.

Use one larger carry count
$$
                         G(j)=2s(jM)-s((1+p)jM).
$$
For $j<b^{l_i}$ it satisfies $G(j)\ge r_i g(j)$. In fact the copies of $j$ in $jM$ at all slots of scale $l_i$ and above are disjoint, including room for the extra $k$ places of the shift and one possible final carry. The entire contribution from smaller slots, even after overlap, cannot reach the first protected slot. If their highest occupied position in $M$ is $a$, their sum after multiplication by $j(1+p)$ is less than $b^{a+l_i+k+2}$. Thus the protected additions proceed independently and the contribution below them is nonnegative by digit subadditivity. This last fact avoids the cost of full-length guards on every copy. When $j<p$ all slots are protected and $G(j)=0$.

At each $Y$ choose the least $i$ with $p+Y\le b^{l_i}$. Then (2) times $r_i$ is a lower bound on the sum of $G$ on this suffix. For $i=0$ we have $\log_b(p+Y)\le2k=o(A)$. For $i\ge1$ we have $\log_b(p+Y)>l_{i-1}\ge2k$ and $l_i\le2l_{i-1}$, so $1+\log_b(1+Y/p)\ge l_i/4$. Thus
$$
             \sum_{j=p}^{p+Y-1}G(j)
        \ge c'_b K Y(A+\log_b(p+Y))-O_{b,K}(p).
$$
Since $|E(j)|\le D(A+1+\log_b j)$, the choice of large $K$ gives (1) with $T=E-G$.

## 3. Realization

The five terms in $E-G$ are digit sums with coefficients $\pm1$, counting the two copies of $-s(jM)$ separately. For each negative term $-s(jW)$ take the positive field
$$
             b^d-1-b^{p+1} W,\qquad
                    b^d>N b^{p+1}W+N,\quad d=O_{b,C}(p).
$$
By complementation its digit sum after multiplication by $j\le N$ is $Dd-s(jW)$, including $W=0$. Use one such field at the units end, concatenate the five fields with room for their products up to $N$, and take $v$ to be the sum of the baselines $Dd$. The integer $Z$ obtained is $-1\bmod b$. Since $s(Z)-v=E(1)$ is divisible by $D$, so is $Z$. This proves the lemma and the individual bound by digit lengths. $\square$

## 4. Signed contraction

Use $C=10(D+1)$ and take $L=\lceil C_2p\rceil$ with $C_2$ sufficiently large in terms of $C_1,b$. Start $0\le r_N\le C_3N$ for a fixed $C_3$ and run from $j=N$ through $p$ by
$$
 r_{j-1}=\begin{cases}
          r_j+s(r_j)+T_j,& r_j\ge0,\\
          r_j-1-s(-1-r_j)+D(L+\nu(j))+T_j,&r_j<0 .
         \end{cases}                                                \tag{3}
$$
Fixed bounded additions to a fixed number of first updates are allowed. Uniformly,
$$
                    |r_{p-1}|\le C_4 p,\qquad |r_j|<b^L
                             \quad(p-1\le j\le N).                  \tag{4}
$$
Here $C_4$ depends only on $b$ and the choices of constants in the lemma and $L$. The cutoff may also depend on the additions and $C_3$.

Indeed up to a provisional ceiling $Np^2$ in magnitude every step changes the value by $O_b(p)$ and the digit costs are at most $2Dp$. This verifies the ceiling and the chart. Negative inputs gain at least $p$ and new negative entries have depth $O_b(p)$, giving the lower bound. For a nonnegative endpoint start the suffix at the last negative input if present. Its output is at most $O_b(p)$ and all subsequent states on that suffix of length $Y$ are at most $O_b(p(Y+1))$. For an entirely nonnegative list use $Y=N-p+1$ and the added $C_3 N$ in the height bound. Thus on either suffix all positive digit costs are at most $D(\log_b(p+Y)+O_b(\log p))$ for sufficiently large $k$. For the first step from below use $D(L+p)$ as an upper bound on the extra gain apart from $T_j$. Sum (1) over this same suffix. The term $p/k^4$ absorbs the logarithmic overhead and, on the full list, the $C_3N$ initial value as well. This proves (4).

The [finite checks](verify_carry_mask.py) include the lower count, the protected and overlapping slots, and the realization with both signs. The construction is used in [PowerPlacements](PowerPlacements.md).
