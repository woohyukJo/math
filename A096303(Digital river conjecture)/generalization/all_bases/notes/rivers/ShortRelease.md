# A narrower hold interval at a one-unit difference

**Status.** Conditional hand proof for fixed bases. We use an ordinary comparison near a power minus the preceding power. Every input in a linear interval about that point succeeds at speed one, including inputs selected by physical paths. This is an explicit version of the canonical exclusion in [TerminalLaunches, Section 4](../comparison/TerminalLaunches.md).

Use $b\ge128$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. Fix one minimal rotation orbit on a stable nonzero cycle. Let $c$ be its exact finite-peak threshold, $g$ its first coefficient for the line $bt$. Assume
$$
              -D/5\le c\le\lceil b/3\rceil,\qquad
                        0.22 b\le g-c\le0.68 b.                    \tag{1}
$$
Write $P=b^h$, $Q=P/b$, $R=Q/b$, $U=R/b$, $H=Dh$.

## 1. An interval of successful unit launches

If the line $t$ occurs at $c$ then at that coefficient a launch
$$
 x'=F(x)+c-s(t),\qquad x(t)-t+c-1\equiv2^t p\bmod D
$$
from any of clocks zero, one or two in
$$
                     |x-(Q-R)|\le\epsilon_b R                       \tag{2}
$$
continues forever at speed one. Here $p$ belongs to the chosen orbit, $\epsilon_b>0$ is fixed, and $h$ is sufficiently large. We need this only for clock zero. The proof uses a shift into a faster comparison at coefficient $a=c+D$.

**Upper estimate.** The arguments for bounded leads in [FastBand, Section 3](../comparison/FastBand.md) apply at $a$. Here are the two mass tests with the new constants. At time scale $S=b^n$ and position scale $B=bS$ put
$$
         j=\lceil0.055b\rceil,\qquad \theta=j/b,\qquad
                               l=\lceil0.88b\rceil .
$$
At the weight $r$ of parameter $0.95b^2$ in [FastDelay, (5)](../comparison/FastDelay.md) we have
$$
                       r^{a-g}(r^j-r^b)>1-r^l .
$$
In fact for $\lambda=-\log r$ use $\lambda b<0.041$ and bound the ratio of the right side to the left by
$$
   \frac{l}{b-j}\exp\!\big(\lambda(a-g+(b+j-l)/2)\big)
       \le\frac{0.88+1/128}{0.945-1/128}
               \exp\!\big(0.041(0.78+(0.175+1/128)/2)\big)<1
$$
by the increasing hyperbolic sine quotient. Thus a nonnegative portion from height at most $\theta B$ cannot hit $B$ by $lS/b$.

On any subsequent excess take $z=\exp(-\gamma/b)$, where $\gamma=6.55$ for $(g-c)/b\le0.38$ and $4.7$ otherwise. The support condition of FastDelay holds since
$$
 \sum_{i=0}^D z^i\ge b(1-e^{-\gamma})/\gamma
        >\begin{cases}e^{6.55\cdot0.38}&(\gamma=6.55),\\
                        e^{4.7\cdot0.68}&(\gamma=4.7).
          \end{cases}
$$
For the actual coefficient $a+1-l$ after translation we have
$$
                  z^{l+g-a-1}(1-z^{b-l})<1-z^j .
$$
Indeed $l+g-a-1\ge0.10 b$ or $0.26 b$ in the two cases. Use $b-l\le0.12 b$, $j\ge0.055b$. This is the strict exclusion of an excess $\theta B$ by the end of the cell. Both tests also work on the matched cells of FastBand, since a spatial carry lowers the excess coefficient.

Apply these caps on the $b^3$ smaller cells used there. On the last interval before each coarse pivot the upper coefficient is at most $a+1-2D=c+1-D\le-\lceil D/2\rceil-3$. The fresh crossings have height $O_b(n)$, so at the pivot clock the upper excess is $O_b(n)$. This proves the bounded-lead projection from polynomial starts, as in that note. All shifts remove high powers from both coordinates and preserve the rotation orbit.

**Lower estimate and uniqueness.** The count of FastBand, Section 4, gives a strictly early hit at $a$ for targets $q b^k$ with $1\le q\le b$, even from arbitrary nonnegative heights below the target at clocks zero, one or two. Indeed $a\ge0.8D>3D/4+3$. Larger coefficients through $D+\lceil b/3\rceil$ only improve the count and deficit inequalities. For the final digit use **five** occurrences of $D/2\le d_t<3D/4$ instead of four. Here $d_t$ denotes the comparison phase. There is room since $5(2\lceil\log_2 b\rceil+2)\le b-5$. If there had been no hit before the deadline $T$, the count would give $m_{T-1}\ge2$, hence
$$
                     x(T-1)\ge bT-a+d_{T-1}+2D>bT .
$$
The table thus has only positive leads. By projection and the transfer permutations of FastBand, Section 5, it has exactly one record per tag.

Use this table with $S=U$, $B=R$. In (2) subtract $Q-R$ in position. Up to the first hit of $R$, a negative position $y$ has digit contribution $D(h-2)-1-s(-1-y)$ at coefficient $a$, and a nonnegative one uses its ordinary digits. This follows directly from borrowing below $Q-R$. The parameter in (2) is unchanged because $Q-R\equiv D\bmod D$. The signed entrance proof of [BandRows, Section 2](BandRows.md) applies. Its clock shift uses the lower comparison at $a-1\ge\lceil b/2\rceil+8$, with arbitrary nonnegative boosts. Its initial recovery and changes of shift use a sufficiently large fixed additional boost. Its upper estimates and strictly early final passage have just been proved. The signed rule on negative inputs is exactly the lower signed rule used there, without any physical boost. Hence all starts of a given parameter in (2) meet at the common first hit of $Q$ in the original position, and stay positive through that hit. The common hit is at a given clock, including when the starting clocks differ.

**One successful start in the interval.** The unit line is strictly supported by [LaunchRectangles, Section 2](LaunchRectangles.md). Let the stabilized unit record of tag $p$ be a miss or a positive-lead hit. In the miss case all large inputs at clock one succeed there, as proved in that section. In the hit case one can work directly with the signed permutation of [SupportedRecords](../comparison/SupportedRecords.md) at order $N$. Write $X=DN$. At a positive lead $\tau$ the deficit just after the hit is $X-2-c-F(w)-s(\tau-1)$. Its following $\tau-1$ updates each apply $F$ and add a fixed integer. Thus the deficit $v$ at clock zero is $X+O_b(\log X)$. At clock one the position is $X+c-2-F(v)$. Make this negative by prescribing a sufficiently long, **fixed** last string of digits $D$ on the first deficit. This works since $F(v)-X$ is a sum of nonnegative digit sums, including that first digit sum, plus a fixed constant, and $D$ is prime to $b$. At clock two the signed update then gives height $X+O_b(\log X)$. It stays on the ordinary rule until the next stabilized record. Indeed protect it to time $K N$ by the reverse estimate, then use [TwoWeights, (3)](../comparison/TwoWeights.md) on any fresh ordinary portion at later clocks to exclude the required next record if a sign loss intervenes. This is the same protection argument as for a miss, with $K$ sufficiently large and the starting clock two. The resulting ordinary launch succeeds.

We may set $X=Q-R+O_b(1)$ with the prescribed residue, so this supplies a successful input of the required parameter in (2). Its transfer order $N$ is unrelated to the order of the fast cell. The common first hit now proves the assertion for the entire interval. No density statement about the actual chosen launches is needed.

## 2. Application to the clock of a hold

Assume [BothSpeeds](BothSpeeds.md) with $W\ge2$. In a failing block $j$ take its post-hold orbit $i$, write $c=c_i$, $q=j+C-c_i$, and let $t_*$ be the last hold. Require (1) on this orbit. Work in the case $t_*>(q-1)Q$, automatic for $C-c_i=1$. Put $j'=q-1$, so $C+j-j'=c+1$. We claim
$$
        \boxed{\quad j'Q<t_*<j'Q+U+h^3,\qquad w(j'Q)>P-2R .\quad}      \tag{3}
$$
Here $w$ is the physical depth. The input at $j'Q$ is read after any hold there.

First $w(qQ)>2R$. If it were smaller or equal, its ordinary trajectory at $c$ through the next $Q$ clocks would have peak at most $Q+O_b(h)$. For the one-cell cap use the weight $2/3$ at the unit line bound in LaunchRectangles. It requires
$$
                  V_{2/3}(2/b)+V_{2/3}(1/b)<1,
$$
which holds since $2+2/3<\sum_{l=0}^D(2/3)^l$. A hit above $Q$ is delayed by a fixed fraction of $Q$ after local time $R$, so the excess has peak $O_b(h)$ by ExactFloor. A negative output would already contradict the required nonnegative portion. The excess at the following column would be at most $O_b(h)$, contradicting the second column of LaunchRectangles.

Suppose $t_*\ge j'Q+U+h^3$. Through clock $j'Q+R$, if already reset, every fresh nonnegative portion is at coefficient $c$ on removing $j'Q+U$ in time. It has delay at least $h^3$ there and height $O_b(h)$, so its peak is $O_b(h)$. Through the remaining interval from $j'Q+R$ to $qQ$ use the last nonnegative portion after the hold. Subtract $j'Q+R$ from its clock. Its entry height is $O_b(h)$ whether the hold was earlier or later than $j'Q+R$. The coefficient is again $c$. At the deadline $(b-1)R$ use the proof of LaunchRectangles, (7), at scale $R$. Its low alternative contradicts the bound $2R$ just proved. The high one gives a continuing unit record at $(b-1)R$, hence
$$
                         w(qQ)=Q-R+O_b(h).
$$
If there is no unit line this alternative was already excluded in that proof. Otherwise Section 1 shows that the ordinary unit launch from this position at clock zero is successful. That contradicts the required first column. This proves the time bound.

The second assertion of (3) now follows as in BothSpeeds, Section 4, with the same weak weight. If the depth were at most $P-2R$, the last nonnegative portion to the tentative hit by local clock $U+h^3+1$ would require
$$
      V_r(1)-V_r(1-2/b^2)\le V_r(1/b^2),\qquad
                         r^{2D-1}(1+r)\le1 .
$$
This is impossible since $r^b>0.959$. Thus a putative exceptional hold must use an interval shorter by a factor of $b$ to leading order than the one in BothSpeeds. $\square$

The [checks](verify_short_release.py) include the two weights, the order of the borrowed digit, the resulting clock coefficients and the congruences at the fast hit. The counting application is [DenseEntry](DenseEntry.md).
