# Alternating phases on one ordinary clock

Let $b\ge4$, $D=b-1$ and $m$ its odd part. Use an even-length nonzero doubling cycle $\mathcal R=A\sqcup B$ modulo $m$, with $2A=B$ and $2B=A$. Suppose $b$ is even, so that row-index resets by $b^h$ preserve the two sets. Negation need not preserve either set.

We use the notation of [FiniteReduction](FiniteReduction.md) with $q=1$ and the following local hypotheses.

| Chart phases | Exit coefficient | Bounded coefficients | Lag needed |
|---|---:|---|---|
|$-A$|$c$|through $c-1$|at $c$|
|$-B$|$c+1$|through $c$|no|

The hypotheses mean the conclusions of [FiniteExit](FiniteExit.md) and [FiniteBounds](FiniteBounds.md) in the indicated ranges, including the bound on late entries at the exit coefficient. For the lag estimate one can use any additional restrictions forced by an exit theorem. We also use the resulting signed induction in [FiniteSigned](FiniteSigned.md) with phase set $\mathcal P=-A$, constant $1-c$ and $q=1$.

**Theorem.** For every sufficiently large fixed $k$,
$$
 N_e(\mathcal R)\le\sum_{\chi\in A}|\mathcal O_0(Dk-1,\chi)|
$$
for every fixed $e\ge0$. In particular when the right side equals $|A|$ this leaves at most half the original number of phases. When $|A|=1$ and the starting output is unique, the cycle is a single meeting class.

**Proof.** Let $h$ run through $b^k,b^{b^k},\ldots$. Use $P=b^h$, $Q=P/b$, $K=Dh$, $d=P-K-c-2$. Use four prefixes $b-1,b,b+1,b+2$, with respective coefficients
$$
 c+2-D,\qquad c+1,\qquad c,\qquad c-1 .
$$
All coordinate rules, phases, overshoot bounds and estimates on positive portions are as in FiniteReduction. In particular at physical phase $\chi$ the positive and negative charts have phases $-\chi$ and $-2\chi$. Either a skip or a repeat interchanges the sets $A,B$, since the phase is divided or multiplied by 2. A mere sign change preserves the phase. A small positive bound will mean $K+o(h)$ and a small negative magnitude will mean polynomial in $h$.

### The first prefix

Both negative charts are bounded since $c+2-D\le c-1$. It suffices to handle a surviving original positive chart in physical phase $A$. Use the excess above $(D-2)Q$, at coefficient $c$ and chart phases $-A$. An aligned checkpoint would force exit through $3Q$. If the excess is present initially, discard the possible short initial segment ending by a lower exit, just as in FiniteReduction. The lag bound gives $v_Q\le (D-2)Q+Q/2$. Indeed crossings from below inject at most $D(h-1)+c-2$. On the remaining blocks use the excess over $(D-1)Q$, with coefficient $c+1-l$ for $i=lQ+t$, $1\le l\le D$. The gap ensures late entry on $l=1$, and the other blocks are bounded. Thus the final positive coordinate is at least $Q$ for large $h$.

Consequently in row zero of the second prefix an input in phase $A$ is small or has $y\ge Q$. An input in phase $B$ can be arbitrary. Any row-one input is small and nonnegative. The argument for a negative input on the old last row is the one in Section 2 of FiniteReduction.

### The second prefix

Here the coefficient is $c+1$. In phase $B$ a positive row-zero input uses chart phases $-B$, hence exits. The possible short lower exit gives a bounded positive coordinate after a skip. In phase $A$ a row-zero input with $y\ge Q$ may survive in the positive chart. An upper exit is late by the gap, so the negative chart in $-B$ stays small. A lower exit gives a small nonnegative coordinate after a skip.

For any small nonnegative start in row zero or one with phase $A$, the first negative chart has phase in $-B$ and starts at index 0, 1 or at height $K-o(h)$ at index 2. It forces a row repetition, including the possible short lower exit and re-entry treated in Section 3 of FiniteReduction. The same argument applies to a bounded nonnegative start at a bounded index after a short exit. A skip from a surviving original positive portion in phase $A$, even at a later index, instead puts the path in phase $B$.

For phase $B$ we allow unrestricted behavior of the negative chart until its first repeat. If that repeat occurs, the phase becomes $A$, the entry is late by the distance traversed since the last small entry, and the new chart in $-B$ stays small. Thus there are at most two repeats and any negative input remaining in phase $A$ is small.

In row $P$ a negative input uses the old prefix until it gives an output $v'<P$. If $v'<0$ this gives the new row one with a small positive coordinate. If $0\le v'<P$ and the old phase was $B$, use the next row zero at $y=P-1-v'$ with phase in $A$. If the old phase was $A$, keep the signed representation in row one with small $y=-1-v'$ and phase in $A$. A nonnegative arrival in row $P$ is small or is the surviving original case in $A$.

### The last two prefixes

At coefficient $c$, a positive row-zero input in phase $A$ has chart phase in $-A$ and exits. The negative chart in phase $A$ is bounded from every small entry, including the signed row-one start. An exceptional short lower exit of the positive chart skips to phase $B$ with a bounded nonnegative coordinate. The only other phase-$B$ inputs are small nonnegative ones in row zero or one. Their negative chart is in $-A$, so a repeat is forced by the same early-entry argument. This puts them into $A$ and leaves the negative chart bounded.

Every path therefore enters the final interval with phase in $A$ and a small signed coordinate, allowing the usual last-row convention. At coefficient $c-1$ both charts have the required small bounds. At the terminal window we have the signed rule with $K=Dh$, $\epsilon=1$, constant $1-c$ and phases in $A$, since $2^P A=A$. The signed count inequality and the outer prefix of FiniteReduction complete the proof. All four intervals fit in the suffix since $(b+3)P^2+P<b^{2h+2}$. $\square$

In base six use $A=\{1,4\}$, $B=\{2,3\}$ and $c=1$. In the decimal cycle of length two use $A=\{3\}$, $B=\{6\}$ and $c=0$. The individual proofs [SixSigned](../../../base06/notes/SixSigned.md) and [DecimalThree](../../../base10/notes/DecimalThree.md) include their own starting cases and quantitative versions of the estimates.
