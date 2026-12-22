# Three representatives in base seven

> **Historical note.** The shorter [three-class bound](../../base07/notes/SevenHand.md) and the [two-class theorem](../../base07/notes/SevenMeeting.md) followed this reduction to adjacent representatives.

This working argument extends the upper-bound construction of [Note 02](../../all_bases/papers/BeyondTernaryRivers/BeyondTernaryRivers.tex) to base 7. It uses a second reduction at a fixed pivot, as in [the zero-cycle argument](../../zero_cycle/notes/AlignedZero.md), but does not require alignment. The numerical premises are checked by [verify_seven.py](verify_seven.py). They concern fixed early comparisons. There is no upper bound on the starting numbers.

**Claim.** For any fixed integer $e\ge0$, the map $T_e(x)=x+s_7(x)+e$ has at least two and at most three classes on the permitted starts $x+e>0$. All $3\mid x+e$ lie in one class. To prove there are exactly two it suffices to identify two prescribed adjacent representatives at arbitrarily large scales, as described below.

Write $D=6$, $s=s_7$, $F(x)=x+s(x)$, $G(X)=\max_{0\le x\le X}F(x)$ and $\log=\log_7$. The lower bound follows from $T_e(x)+e\equiv2(x+e)\pmod3$. The upper bound follows in five steps.

## 1. Comparisons

The unrestricted reverse comparison $R_c(H)$ uses the decreasing updates
$x'=\max(H,G(x)+c-s(i))$ on $i=7^n-1,\ldots,0$. For each row of the following table, start at $V$ and use the indicated length at coefficients $c-1$ and $c$. The former ends at most at $V$, and both have peak at most $U$. Concatenation over all nonfinal blocks, followed by the last block, gives $R_c(H)\le U$.

| $H$ | $c$ | Length | $V$ | $U$ |
|---:|---:|---:|---:|---:|
|49 |1| $7^3$ |236|859|
|49 |2| $7^4$ |859|2808|
|98 |1| $7^4$ |530|1629|

In the forward direction use the exact rule $x'=F(x)-c-s(i)$ for $c\ge0$. Permit restarts at most at 168 at arbitrary times. The peak is at most 401 and the output, if present at $7^4$, is at most 168. This is verified by propagating sets. Only $0\le c\le\max_{x\le168}s(x)$ need checking. The same peak and return hold for $v'=F(v)+1-s(i)$ in each of two situations.

* The phase is arbitrary, the input is strictly below $i$ throughout, and entries have size at most 168.
* Entries have size at most 42, all at $i\ge60$. Strict lag is unnecessary here.

The second peak is at most 400. For larger powers subtract the nonzero high prefix of the clock and use the forward comparison with nonnegative cost. This proves the two continuations. The power-floor induction of the zero-cycle note, Section 4.1, now applies without alignment. The third-power peak and return at exponents $6r+1$ for floor $7^r$, $r\ge3$, follow from the same pivots because the excess updates are exact below the next pivot.

We record an unrestricted bound $R_1(7^r)\le7^{6r}$ for $r\ge2$. The first row covers $r=2$. At $r\ge3$ the excess over $7^r$ for coefficient zero is bounded by $R_1(6r)$. If $6r\le98$, this gives $R_0(7^r)\le7^r+1629\le7^{r+1}$. Raising the coefficient once as in Note 02 gives exponent at most $3r+6$. Otherwise $r\ge17$ and $6\lceil\log(6r)\rceil\le r+3$ (direct at 17 and 18, then use $6(2+\log r)\le r+3$). By induction $R_0(7^r)\le7^{r+4}$, and one raise gives exponent at most $3r+15$. Both exponents are at most $6r$.

The coefficient estimates give $R_8(49)\le7^{2048}$ and $R_{12}(Y)\le7^{Y/120}$ for $Y\ge7^{343}$. Here the proof in Section 4.2 of the zero-cycle note applies directly to the unrestricted comparisons. We will also use $R_c(X)=X+o(X)$ at fixed $c$ from Note 02 for the final physical embedding.

## 2. The diagonal at arbitrary phase

Use $v_{i+1}=F(v_i)+1-s(i)$. A checkpoint $v_i\ge i$ forces upper exit through $E$ by time $E$ whenever $i\le v_i<E=d\,7^n$ with $1\le d\le6$. At equality follow the diagonal. At a strict checkpoint split at the highest differing digit into clock $i=C-u$ and value $v=C+z$, at digit position $k$. We have $C+7^k\le E$. Write $r=C-v$.

The first new displacement is $6k-2-F(z)-s(u-1)$. A loss requires $1\le u\le6k$, $0\le z\le6k$. Before $C$ any continuing lag gives $r'=F(r-1)-s(u-1)$. At $C+j$ with $r>0$ use $r'=F(r-1)+1-6k+s(j)$. The check of all losses for $1\le k\le4$ after deleting the common high prefix gives 1164 recoveries inside the local blocks. At $k=0$ loss is impossible.

For $5\le k<1024$, use consecutive groups $[l,h]$ with $h=\min(1023,l+\lfloor l/8\rfloor)$. Starting at zero and reading $j=6h-1,\ldots,0$ take the upper bound
$$
 R'=\max(6h-2,G(\max(0,R-1)))-s(j).
$$
This permits a fresh loss at any index. The peak is at most $36l$ and below $7^l$. From the endpoint, each post-boundary step while positive has upper bound $G(R-1)+1-6l+s(j)$. In at most five steps we get $R\le0$.

For $k\ge1024$ put $p=\lfloor\log(6k)\rfloor$. Use the pivot $2\cdot7^p$ if $6k\le2\cdot7^p$ and $7^{p+1}$ otherwise. For the reverse variable $r-1$ the coefficient is $-1$ and the entry after loss is at most $6k$. Thus the displacement is at most
$$
 21k+1+R_1(6(p+1))\le24k .
$$
Indeed $Y=6(p+1)\le98$ uses the bound 1629. For $16\le p\le23$ the pivot 343 and $R_2(49)\le2808$ give $R_1(Y)\le3151$. For $p\ge24$ take $q=\lfloor p/6\rfloor-1$. Then $6(p+1)\le7^q$, first on $24\le p\le29$ and then by increasing $p$ by 6. Thus $R_1(Y)\le7^{6q}\le6k/7^6$. Hence the displayed bound holds throughout. As $s(r-1)\le6\lceil\log(24k)\rceil<k/2$, five steps suffice to reach the right of the boundary.

If recovery has not already occurred, the first right-side pair is $(j,x)$ with $x=-r$ and $0\le x<j\le5$. For these 15 pairs iterate the original diagonal until a checkpoint or a negative output. This takes us at most to $j=9$ and a negative output lies in $[-5,-1]$. In this latter case the true displacement is positive at most 5 and the next update gives at most $G(4)+1-6k+\max_{j\le9}s(j)\le-15$ for $k\ge5$. This is a checkpoint. All the local values fit inside the adjacent blocks. Advancing through successively later checkpoints proves upper exit.

The endpoint cap in Section 4.4 of the zero-cycle note now holds without a phase hypothesis. Start its induction at depth 5 with the unrestricted strict-lag comparison above. At depths through 28 the entry ceiling is still $6n\le168$. At greater depths use its power-floor argument.

## 3. The second intermediate scale

Let $P=7^7$ and $\Delta=43\cdot60$. A strictly lagging run with arbitrary initial index and value at most $3(7^6-1)$ has value at most $P-\Delta$ at every power $7^j\ge P$, if present. At $P$ translate on the last $7^5$ clocks and use the strict-lag result with entry at most 30. At successive powers, on $i=d7^j+t$ while $z=v-P\ge0$, the excess follows
$$
 z'=F(z)+2-d-s(t).
$$
A crossing injects at most 42. In the first block the previous gap delays crossing to $t\ge60$, so the late estimate gives return at 168. Subsequent blocks use nonpositive coefficient and preserve the bound $z\le401$.

For the last $4\cdot7^3$ steps let $y=P-1-v$, $u=7^{j+1}-1-i$. At a nonnegative input the lower update is $F(y)+5-s(u)$, and at a negative one it is $y+46-s(-1-y)-s(u)$. These are the formulas at $j=7$, the smallest possible exponent. Since $v_i-i$ doubles modulo 6, after one step it is even. It then alternates between $2,4$ or stays zero. Consequently $y\equiv u-\phi(-1)^u\pmod 6$ for a fixed $\phi\in\{0,2,4\}$ over this segment. The test from $y\ge-402$ gives lower endpoints $3743,6487,6405$, respectively. If the run begins fewer than $4\cdot7^3+1$ clocks from the end, use $3(7^6-1)+(4\cdot7^3+1)43<P-\Delta$. This completes the induction without demanding that the phase itself vanish.

## 4. Signed descent

Return to the signed update, size bounds $U(K),W(K)$, and parameters of the zero-cycle note. Replace the requirement of a single output on one phase by at most **three** outputs on the full input interval. Choose $k_0=6$, $k_{i+1}=(7^{k_i}-1)/6$ twice, and $k_{i+1}=7^{k_i}$ thereafter. Every step has the same bounds as there with the following changes.

* At the first single-word descent the positive excess is at most $R_1(36)\le859$. Entries on the negative side and in the lagging word are at most 168, and their peak after the lagging word is at most 401. Take the first copy at $u=7^4=2401$ with parameter 35. The signed test from all integers in $[-686,1629]$ leaves precisely $-8,6,8$ at $u=1938$.
* At the second descent use Section 3 of this note. The second positive bound is at most $7^6+R_2(49)\le7^6+2808$, by the pivot $7^6$.
* At the first two-word descent use $6k_0+13=49$ and $k_1=19608>2048+3$ for the two successive sparse pivots. Subsequent descents use $R_{12}$ as above. In the second preparation word, an early re-entry from the upper excess takes at most two steps. If below its clock, it is one of the 15 early pairs. Upon a negative local exit, the next input has positive excess at most 4 and immediately gives a checkpoint, by the formula $v'=6k-1-F(z)-s(j)$ at small $j$.

All copies use identical remaining clocks for the inputs, so the number of outputs cannot increase. This proves the three-output assertion at arbitrarily large scales, including $K=6h$ with $h=7^{k_i}$.

## 5. Consequences for the actual rivers

Use the three physical blocks of Note 02, Section 8 with $h$ as above, $A=7^h$, $c=A-6h-1$ and drift $c-1$. The translated diagonal now uses the unrestricted exit lemma of Section 2. An early entry below its clock in the active block is still $(1,0)$, which gives $(2,0)$ and $(3,-1)$ and hence a new checkpoint at 4. Both the forward and reverse estimates apply without phase restrictions. The three-output bound therefore covers all starts in $[0,6A^2]$. The three artificial starts at $8A^2+j$, $j=0,1,2$, pass through the same signed word, and their residues modulo 3 stay distinct through simultaneous updates. They exhaust its three outputs. Lifting a prefix of digit sum $c-1-e$ proves the upper bound for every drift $e$.

At the position $X$ of the first artificial start after this prefix is added, $X+e\equiv1\bmod3$. Thus all multiples of 3 after the shift meet the third representative. The only remaining test for two classes is meeting of $X$ and $X+1$ for unboundedly many scales. The ordinary clock gives no time difference between them. The claim above is an upper bound of three, not a complete two-class proof.
