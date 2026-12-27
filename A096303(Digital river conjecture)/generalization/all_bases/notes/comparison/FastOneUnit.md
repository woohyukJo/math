# One additional unit after an actual speed-$b$ hit

Let $b$ be sufficiently large and use $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. Use the ordinary comparison with normalized phase $x-i+a-1\bmod D$ on the nonzero minimal orbit $\mathcal P_r$ in [FastRecords](FastRecords.md). Put $g=g_r$, the first exact coefficient at speed $b$.

**Theorem.** If the stabilized list at $g$ contains **any hit**, including one at lead zero, the signed lower conclusion of [FastBracket](FastBracket.md) holds starting at $g+1$. Explicitly, use ordinary digits on nonnegative inputs and $DN-1-s(-1-x)$ on negative inputs in $[-b^N,0)$ with $N\ge h$. Allow nonnegative multiples of $D$ as extra gains while imposing the phase of the actual coefficient. For any $g+1\le a\le2b$, from clock zero, one or two with height at least $-2DN$, every target $E=j b^h$, $1\le j\le b$, is hit by $E/b$ or missed there by $O_b(1)$, for all sufficiently large $h$. There is no earlier exit through the lower edge.

In particular there is the following dichotomy on every orbit.

* If some tag has a hit, the coefficient one unit above $g$ suffices for these lower bounds.
* If there is no hit, every tag has a miss. Then at $g$ every sufficiently large ordinary start at clock zero or one is successful at speed $b$ by FastRecords, Section 4.

We use the first case mainly when $g=f_r$, since $g+1\ge f_r+2$ already suffices. The point of an actual hit is that the tracking width can be as small as $b^2$. At speed $b$ the two digit lengths in a matched wait differ by one, and the extra $-D$ in the deficit rule controls the recovery within this width.

## 1. A smaller witness

Use
$$
       n=\lfloor b/10\rfloor,\quad B=b^n,\quad S=B/b,\quad
                 W=b^2,\qquad a=g+1 .
$$
In particular $-0.01b<g<0.55b$ for large bases. For any incoming phase parameter on the orbit take $1\le l\le|\mathcal P_r|$ such that the phase at $lS$ is a tag of a hit. There is an upper witness at $g$ from height at most $D(n+1)+2b$, at an arbitrary clock $i_0\in[0,lS]$, reaching $lB$ by $lS$.

To see this start with an arbitrarily high witness of that hit, with its same tag. Descend one digit at a time as in [FiniteSpeedB, Section 2](FiniteSpeedB.md). On each level the bound (5) of FastBracket on successive cells places the first hit inside the last cell. The inherited excess is at most $2b$ and every new crossing has the bound from the number of digits. This gives the identical hit and tag on removing the final matched prefixes, down to position target $bB$, time $bS$. At that order take the last $l$ cells as in [FastTracking, Section 1](FastTracking.md), retaining the small entry bound instead of the whole polynomial allowance. Each such entry is below $0.12W$ for large bases. The initial position pivot $(b-l)B$ is positive, so the original polynomial floor cannot itself furnish a larger entry there.

## 2. Two elementary bounds on deficits

Take an aligned positive level $Y$, a multiple of $B$ of order $q=\nu_b(Y)\ge n$, and clock $Y/b$. In the waiting argument of FastTracking, Section 2, use
$$
            M_q=\max(W+1,Dq+2b),\qquad R_q=30M_q .
$$
A deficit $v=Y-1-x$ after a fall or a near hit of width $W$ is bounded by $R_q$ until a return or this clock. Indeed it enters at most at $M_q$ and the upper coefficient in the reversed rule is $-D-a$. Write $l'=\lceil\log_b M_q\rceil$. Take $Y_*$ to be the next multiple of $b^{l'-1}$ at or above $M_q$ if its multiplier is at most $\lceil b/5\rceil$, and $b^{l'}$ otherwise. Then $Y_*\le5 M_q$ and $s(Y_*)\le\lceil b/5\rceil$. Above $Y_*$ the upper coefficient is less than $-\lceil D/2\rceil-3$ and each crossing has height at most $Dl'$. The upper ceiling of [SpeedB, Section 1](SpeedB.md) gives excess at most $3bDl'\le 12 M_q$ since $M_q>b^2$. This proves the wait bound strictly inside the digit chart. The same choices of higher watched levels as in FastTracking are valid.

For the second bound work on the following $l$ clock cells, until a new matched level is reached. At the origin take $q=N$. On negative local inputs, with $z=x-Y=-1-v$, we have
$$
                           v'\le F(v)+1-Dq-a+s(i)
$$
where $i$ is the local clock. An initial negative input of deficit at most $R_q$ recovers by clock $2000$. Indeed $R_q/(Dq)\le 400$ and the digit costs of $v,i$ and $1+|a|$ together are less than $Dq/2$ uniformly through these clocks as long as $v\le R_q$. This includes the allowed initial delay.

Every fresh negative entry has deficit at most $D(n+1)+2b<0.12W$ by the matched prefix inequality of FastTracking, Section 4. On the remaining negative inputs the coefficient after $F(v)$ is at most $l-D-a<-0.88b$. For this last inequality use $|\mathcal P_r|<b/12$ and $a>-0.01b$ in the short case. Otherwise the whole period is at least $b/12$, $a/b=1/2+o(1)$ by (2) of FastBracket and [GroupSpeed](GroupSpeed.md), and $l<b/2$.

Use the pivot $\lfloor b/4\rfloor b$ in this last bound. On the excess the upper coefficient is below $-0.60b$ and crossings have height at most $2D$. The cap $7b+\lfloor b/2\rfloor$ is invariant there: below $7b$ use $F(v)\le 7b-1+D+6$, and on the remaining part the digit sum is at most $7+b/2$. Consequently all fresh deficits are below $0.27W$ for large bases. This is an absolute bound inside the initial digit margin, stronger than just bounding the recovery time.

## 3. Finishing the transfer

Begin tracking at the later of $i_0$ and the first nonnegative local input after the possible initial negative run. If $i_0$ is later, $U(i_0)<0.12W$ for the reference and any current deficit is below $0.27W$. Otherwise the upper witness advances at most $O(b)$ on each of at most $2000$ steps since its height stays below $W$ on these clocks by first crossing. Thus $U-z\le W$ at attachment unless a wait intervenes first.

The gap is now $1\bmod D$. Use
$$
                 F(w)\le b^2+1\qquad(0\le w\le b^2,\ w\equiv1\bmod D)
$$
from [ExactLiftMargins](ExactLiftMargins.md). For $z\le U$ this preserves the margin by the same signed subtraction as in FastTracking, Section 4. For $z>U$ use $D(n+1)-1<W$ on the new gap. This follows from the digit bound on the reference and the prefix inequality until any earlier wait.

At the reference hit start the wait with deficit at most $W$ if needed. By Section 2 every group advances to a higher level by its clock or hits the target, as in FastTracking. When less than or equal to $bB$ remains the last required deficit is bounded at fixed base since all these earlier aligned levels have order at most $n+1$. Retention and passage to any higher coefficient are identical to Section 4 there. This proves the theorem. $\square$

The [integer checks](verify_fast_records.py) cover the two caps, recovery from the initial deficit, and the margins for both signs of the gap. See [the last fast period](../rivers/FastPulse.md) for a consequence of the dichotomy.
