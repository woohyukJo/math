# A hand proof of the three-class bound in base seven

Let $s=s_7$, $F(x)=x+s(x)$, $T_e=F+e$ with a fixed nonnegative integer $e$. We prove
$$
 2\le R_7(e)\le3.
$$
Here $R_7(e)$ counts the meeting classes on $x+e>0$, $x\ge0$. The two nonzero residues modulo 3 form one doubling cycle. The question whether its two remaining representatives meet is open in this argument.

This is an alternative to the earlier [base-seven argument](../../legacy/base07/Seven.md). It uses the short comparisons below and [OrderTwoReturn](../../all_bases/notes/comparison/OrderTwoReturn.md), Section 6. No set propagation at the signed starting parameter or table of all local carry losses from the earlier argument is needed.

## 1. Aligned residues modulo 6

We use the ordinary clock $q=1$ with active coefficient 1. An integer is **aligned** here when its relevant residue modulo 6 is even. Doubling takes every integer to an even residue in one step and permutes the subgroup $\{0,2,4\}$ of $\mathbb Z/6\mathbb Z$. On this subgroup reduction modulo 3 is an isomorphism, and the inverse of doubling there is again doubling.

In the physical argument take only the two aligned residues $2,4$ for $x+e$ after that first update. This causes no restriction on meeting classes, since a start meets its image. For the comparison $v'=F(v)+a-s(i)$ use
$$
 v-i+a-1\equiv(-1)^i p\bmod6,\qquad p\in\{2,4\}. \tag{1}
$$
For the signed words read the phase in the aligned subgroup. All translations used below preserve this convention. In detail, a row advance doubles the unnormalized physical residue. The phases of the two charts are obtained by negation and by negation followed by doubling. Simultaneous translations of clock and position preserve (1) up to interchange of $2,4$. In the signed word the quantity $y-t+C+2$ also doubles as the step count $t$ decreases, since the parameters used there satisfy $K\equiv\epsilon-1\bmod6$. Its phase can be recovered by inversion in the aligned subgroup.

At coefficient one use the case $b=7$ in OrderTwoReturn. Its Section 6 proves exit for every checkpoint $v\ge i$ in (1). In particular the required early starts work since at $i=1$ the least nonnegative possibilities are 3 and 5. At index 2 any value at least 2 suffices.

## 2. A bounded comparison and a lag estimate

For upper comparisons allow the inequality $v'\le F(v)+a-s(i)$, retaining (1). A floor permits fresh entries up to that value at each index. A negative output ends a run.

The following table uses a floor of 120 in rows I and IV. Round down the maximum of the incoming ceiling and the floor to the input residue of (1), enforcing $v<i$ first in row IV. Apply the update to this greatest eligible input. It suffices because $F$ is nondecreasing on each residue below 343: adding 6 within this range gives at most two carries. In rows II and III there is no floor. Instead use $\max(16,F(v))+a-s(i)$ rounded down to the output residue, using only 16 before the coefficient and cost if the input is absent. The numbers are the outputs at the end of each seven steps.

| Row | Coefficient $a$ | Input clocks | Initial ceiling | $p$ | Seven-step ends | Peak among outputs |
|---|---:|---|---:|---:|---|---:|
|I|0|0 through 48|120|2|156, 185, 224, 253, 280, 297, 306|310|
|I|0|0 through 48|120|4|154, 181, 216, 249, 272, 293, 316|317|
|II|0|0 through 48|15|2|42, 53, 50, 43, 40, 39, 36|58|
|II|0|0 through 48|15|4|34, 49, 42, 39, 38, 35, 22|57|
|III|$-1$|0 through 48|40|2|49, 42, 39, 38, 35, 22, 1|57|
|III|$-1$|0 through 48|40|4|53, 50, 43, 40, 39, 36, 5|58|
|IV|1|210 through 342|209|2|203, 190, 187, 186, 183, 200, 197, 190, 187, 186, 183, 152, 137, 136, 133, 120, 111, 110, 107|214|
|IV|1|210 through 342|209|4|207, 204, 185, 182, 169, 196, 189, 186, 185, 182, 169, 142, 141, 138, 137, 134, 109, 106, 111|213|

For a decrease of the coefficient by $d\ge0$, subtract $\delta=d\bmod6$, $0\le\delta\le5$, from the state. This preserves the residue convention in the comparison at the previous coefficient. The inequality $F(x+\delta)\le F(x)+2\delta$ gives the required update. A crossing from below $\delta$ in an injection comparison is covered by the 16 term, and in the ordinary comparison at coefficient at most zero such a crossing cannot occur without a fresh start.

At coefficient zero row I stays below 343. On the subsequent blocks $i=49j+t$, $j\ge1$, the excess over 343 has coefficient $1-s(j)$ in the local clock $t$. A crossing from below is at most $17-s(i)$ by $F(342)=360$, giving exactly the injection allowance of rows II and III. Row II applies at the isolated powers of seven, and row III with the state translation on other blocks. The first type returns at most at 36, and the second at most at 10 after translation. Thus the peak of the original state is at most $343+63=406$, or at most 411 after a decrease of the original coefficient.

At a power $7^n$, $n\ge4$, read the last 70 steps using the unrestricted comparison $X' = G(\max(120,X))+1-s(i)$ where $G(x)=\max_{0\le j\le x}F(j)$. Take initial ceiling 411 and clocks $2331,\ldots,2400$, which give the smallest costs, at $n=4$. The ten seven-step ends are
$$
 358,\ 331,\ 288,\ 293,\ 292,\ 289,\ 266,\ 225,\ 164,\ 105 .
$$
For $G$ it suffices to try $x$ and the last numbers below the adjacent power cuts $7^l\lfloor x/7^l\rfloor$, by the highest differing digit. This proves return to 120 for every coefficient at most zero.

For coefficient one under strict lag, row IV applies at 210 since a present input is at most 209. Hence $v_{343}\le111$. On $i=7^n+t$, $0\le t<6\cdot7^n$, the coefficient becomes zero. From $n=3$ use the previous peak estimate, followed by the terminal comparison of 70 steps on the original clock. This gives return to 120 at every higher power.

## 3. Arbitrary input sizes

For $a\le0$ and floor $7^r$, $r\ge3$, put $d=\max(6,r+1)$ and $L=2d+1$. We claim a peak below $2\cdot7^d$ and return to the floor at $7^n$ for $n\ge L$. For $3\le r\le19$ use pivot $P=7^d$. The first $7^4$ clocks cannot reach this pivot by $7^r+6d\cdot7^4<P$. On each following length-$7^4$ block, the excess over $P$ has coefficient at most zero after removing the nonzero clock prefix. Its entry from below is at most $6d\le120$. The peak 411 and return at the block end suffice.

For $r\ge20$ take $r'=\max(3,\lceil\log_7(6d)\rceil)$ and use blocks of length $7^{L'}$ with the corresponding $d',L'$. Then
$$
 r'<r,\qquad 7^r+6d\cdot7^{L'}<P,\qquad 2\cdot7^{d'}<P,
$$
using $r'\le2+\log_7 r$ and $L'\le13+2\log_7 r$. Thus strong induction applies to the excess in the same way. The last $P$ steps before $7^n$ have costs at least $6(d+1)$, while the state sum is at most $6d+1$. This proves return by strict decrease, completing the induction. For entries only at clocks $i\ge7^L$ the same peak holds at coefficient one, by removing the nonzero clock prefix on every length-$7^L$ block.

For strictly lagging comparisons at coefficient one with floor $6n$, we claim
$$
 v_{7^n}\le 7^n/2\qquad(n\ge3)
$$
if present. Section 2 covers $3\le n\le20$. For $n\ge21$ put $Q=7^{n-1}$, $M=7^{n-2}$. In the final $M$ clocks before $Q$ subtract $6M$ from clock and position. The excess starts absent by lag. Crossings give at most $6(n-2)$ by $F(6M-1)$ and the prefix cost 6. Original fresh starts are below the pivot. Thus by induction $v_Q\le Q-M/2$.

On $i=jQ+t$ for $1\le j\le6$, the excess above $Q$ has coefficient $2-j$ with entries of at most $6(n-1)$. Set $r=\max(3,\lceil\log_7(6n)\rceil)$ and take $d,L$ as above. The gap delays the first crossing on $j=1$ beyond $7^L$, since $(6n+1)7^L<M/2$ by $L\le13+2\log_7 n$, already at $n=21$. Later blocks use the nonpositive coefficients. Their peaks give $v_{7Q}\le Q+2\cdot7^d<2Q$. This proves the lag claim.

## 4. Consequence for actual rivers

Apply [MovableClock](../../all_bases/notes/common/MovableClock.md) with $q=1$, $c=1$ and $\delta=0$, using the aligned interpretation of Section 1. Here the single nonzero cycle modulo 3 corresponds to the full aligned pair $2,4$ modulo 6. The clock resets may interchange the two entries but always preserve the pair. The early and lagging hypotheses are verified above. In particular the crossing ceiling required by [TerminalOffsets](../../all_bases/notes/common/TerminalOffsets.md) is $6n-1$, within the floor $6n$. The final signed constant is $2D-2q+1-c=10$.

To make the alignment restriction explicit, an actual point at the entry boundary has already undergone an update for every start in the covered initial range, which ends a full interval earlier. Every such point has even shifted residue modulo 6. Restrict all subsequent estimates to these aligned trajectories, including the signed inputs obtained from them. All chart phases are then of the form (1). This uses only inclusion of the actual inputs in the localized interval, so no assertion about signed starting states of the opposite parity is necessary. The final choice of drift needs only equal residues modulo 3, as supplied by [RandomDrift](../../all_bases/notes/rivers/RandomDrift.md).

It follows that at most two classes suffice on this cycle for every fixed $e$. The [zero-label theorem](../../zero_cycle/notes/AlignedZero.md) gives the remaining class, establishing the claimed bounds. $\square$
