# A finite lag bound for the octal speed-eight comparison

Write $s=s_8$, $F(x)=x+s(x)$ and $A=\{3,5,6\}$. In this note the phase condition at coefficient $a$ is $x_i-i+a-1\in A\bmod7$ at every input and output. We use nonnegative portions of
$$
 x_{i+1}=F(x_i)+a-s(i).
$$
An entry may be at any clock. All finite checks specific to this note are in [verify_eight_lag.py](verify_eight_lag.py). The cell estimate also uses [EightGate](EightGate.md), Section 3.

**Lag theorem.** Put $T=8^m$, $m\ge3$ and $J_m=\max(140,7m+20)$. At coefficient 4 take a nonnegative path ending at clock $T$ with initial height at most $J_m$. Suppose that for every positive multiple $D\le T$ of 64,
$$
 x_i<8D\qquad(D-64\le i\le D+2)
 \tag{1}
$$
whenever the input or output is present, using only clocks through $T$. Then $x_T\le7T$.

The extra two clocks in the exclusion are the delay in [EightFourth](EightFourth.md), Section 1. The proof uses a separate numerical bound at coefficient 3. We need it uniformly down to a specified scale in order to start the induction.

## 1. A finite peak at coefficient three

**Lemma.** Put $C=8^k$, $k\ge3$. At coefficient 3, from any entry at most $7C$ on clocks in $[0,7C]$, all present states through clock $7C$ are less than $48C$.

For $3\le k\le6$ apply the scalar upper calculation in the function `small_clocks`. It allows fresh entries at every clock up to $7C$. At clock $i$ round the maximum of that floor and the preceding ceiling down to the residue $i-2+p_i$, $p_i=2^ip_0\bmod7$. Take the greatest $F$ over that residue up to the resulting bound and add $3-s(i)$. One may stop scanning down when the argument plus $7(k+2)$ no longer exceeds the greatest value found, since $s(x)\le7(k+2)$ below $64C$. The peaks in input phase order $3,5,6$ are

| $k$ | Peaks |
|---:|---|
|3|17937, 15884, 16454|
|4|110666, 110666, 110662|
|5|787025, 787089, 787537|
|6|5505681, 5506129, 5505617|

For larger $k$ use Sections 2–3 below.

## 2. Finite costs between cuts

Assume $k\ge7$. Put
$$
 U=C/8,\quad V=C/512=U/64,\quad r=5/6,\quad
 L=\sum_{d=0}^7r^d,\quad W(n)=\sum_{i=0}^{n-1} r^{s(i)} .
$$
A spatial cut $i$ means position $iU$, and clock cut $t$ means clock $tV$. Use allowance $E=140$ for $7\le k\le18$, and
$$
 p=\max(3,\lceil\log_8(7(k+2))\rceil),\qquad E=8^p
$$
for $k\ge19$. In both cases $E<V$. For $k\ge19$, $2p+10\le k-3$ by direct substitution through $p=3$ and $8^p<8\cdot7(k+2)$ thereafter.

From an input at most $iU+E$ the cost of reaching $jU$, $56\le i<j\le328$, is at least
$$
 \frac{21}{20}L^{k-2}\big(W(j)-W(i)\big), \tag{2}
$$
where a step at clock $u$ costs $r^{s(u)}$. We justify the finite endpoint allowances explicitly.

In each interval $[dU,(d+1)U)$ consider the cells of width $B=4096$ as in EightGate. Their indices have the form $b=d8^{k-5}+l$ with $0\le l<8^{k-5}$. Discard the initial $1/64$ of each interval (two zero leading digits of $l$, padded to length $k-5$). This costs a fraction $L^{-2}$ and discards any cells that might be missed through the starting allowance. The full weight of the cell indices in this interval before discards is $r^{s(d)}L^{k-5}$.

For the remaining cells, failure of $F(x)\le bB+s(b)+40$ for some $x<bB$ has the same two causes as in EightGate. Trailing zeros of length 3 cost at most $L^{-3}$ of the interval weight, since when $k-5<3$ the only possible such cell has already been discarded. In the other case the highest differing digit position $q$ satisfies $q\ge588$ and $b\bmod8^q<1+7q/B$. For $q\le k-5$ this costs at most $(1+7q/B)L^{-q}$ as a fraction. Larger orders cannot occur. Indeed $b<8^{k-2}$, and for $q>k-5$ the remainder is at least $l\ge8^{k-7}$. When $q\ge588$ and $q<k-2$ this exceeds $1+7q/B$.

With $D$ the second normalized cost in EightGate and $z=1/L$, put
$$
 \eta=z^2+z^3+\sum_{q\ge588}(1+7q/B)z^q,\qquad
 \zeta=\frac{r^{B-43}}{1-r^B}.
$$
The non-skipped good cells cost at least $D L^3$ times their weight, using the last uninterrupted passages and half-prices at entry and exit. The total weight skipped by whole steps is at most $\zeta$ times the total step cost. Rearranging as in EightGate gives (2), since
$$
 D(1-\eta)/(1+D\zeta L^3)>21/20 .
$$
No limit in $k$ is taken here.

## 3. Twelve advances of the bound

Use an input ceiling of $iU+E$ at clock $tV$, initially $(i,t)=(56,0)$. A later path start is also allowed. Each row below gives the next $j,u,v$. With the preceding pair $i,t$ the following two inequalities hold:
$$
 W(u)-W(t)<\frac{21}{20}L(W(j)-W(i)),\qquad
 s(d)\ge s(j)+2\quad(u\le d<v). \tag{3}
$$

| $j$ | $u$ | $v$ |
|---:|---:|---:|
|64|10|16|
|65|25|64|
|72|106|128|
|77|170|176|
|80|194|200|
|81|209|256|
|96|394|512|
|144|772|1024|
|192|1246|1536|
|217|1745|1792|
|320|2625|3072|
|328|3146|3584|

The function `grid` checks (2)'s numerical factor and (3) with rational arithmetic. The available clock weight from $tV$ to $uV$ is $L^{k-3}(W(u)-W(t))$, so $jU$ cannot yet be reached. On the next clock blocks $dV\le i'<(d+1)V$ the excess over $jU$ has coefficient $3+s(j)-s(d)\le1$ on the local clock. This is an exact identity below excess $U$, and it preserves the phase set. A crossing from below injects at most $7\nu_8(jU)-1$ by (3) and the maximum $F(jU-1)$, which follows by the final length-$U$ block. Here $\nu_8(jU)\le k+1$. Thus all entries fit $E$.

For $k\ge19$ use Section 2 of [EightExit](EightExit.md). It gives peak below $2\cdot8^{p+4}<U$ and return to $E$ at each block end. For smaller $k$ the same section gives peak at most 1206 and return to 140 on lengths at least $8^5$ that are powers of eight. At $k=7$ the block length is 4096. The additional coefficient-one floor test in `small_clocks` gives peak at most 1200 and return to at most 133. The coefficient reduction by a residue in EightExit therefore gives the same 1206 and 140 bounds. These estimates justify the translated range by first crossing.

This advances the pair to $(j,v)$ with the required ceiling. An entry beginning later than $tV$ is covered by the same clock budget or is below the new spatial cut on its first input. The last row reaches clock $3584V=7C$. All peaks are below $329U<48C$, proving the lemma. $\square$

## 4. The lag induction

At $m=3$ use `lag_base`. For each starting clock $i\in[0,512]$ and height $x\in[0,140]$ of the required phase use the exact steps, dropping a path on a negative state or a violation of (1). At a clock $j$ it suffices to test the smallest positive multiple $D$ of 64 at least $j-2$, since $j\ge D-64$ and any other applicable threshold is larger. The greatest endpoint is 2745, less than $7\cdot512$.

Let $m\ge4$, $C=T/8$. If $m\le17$ then $J_m=J_{m-1}=140$. By induction a state at $C$ is at most $7C$. If the path starts later its input also fits $7C$. On $[C,T)$ the prefix 1 of the clock makes the coefficient 3 after clock translation. Section 1 proves the claim.

For $m\ge18$ put $U=C/8$, $I=C-U$. We first show that a present state at $C$ is at most $8C-U$. If $x_C<8I$ this holds already. Otherwise retain the final uninterrupted portion with $x_i\ge8I$ from clock $I$ through $C$. A state at $I$ must be below $8I$ by (1), and an original later entry cannot reach this level. Every crossing of $8I$ injects at most $7(m-1)+2$ above it, using $s(8I-1)=7(m-1)+6$ and $s(i)\ge7$ on $[I,C)$. The maximum of $F$ below $8I$ is attained at $8I-1$ by the last full block of length $8U$.

Subtract $I$ from clock and $8I$ from position. The prefixes cancel exactly since $s(I)=s(8I)=7$. On this portion $x_i<8C$ by (1), using the next multiple of 64 at or above $i$ or $C$ itself. Hence all input digit identities are valid. The new entry height is at most $J_{m-2}$, the phase condition is unchanged, and each exclusion (1) through local clock $U$ is inherited by adding $I$ to its target clock. Induction gives $x_C\le8I+7U=8C-U$.

We must still control the final $7C$ clocks. Any original entry later than $C$ also lies below $8C-U$. A crossing of $8C$ from clock $C$ onwards needs at least $U/(7m+4)$ steps from there, since the digit sum below $8C$ is at most $7m$. Each crossing has excess at most $7m+4$. Consider any nonnegative portion of $y=x-8C$ on clock $u=i-C$. As long as $y<56C$ the prefixes of position and clock cancel, so its coefficient is 4. If it enters at $u_0$, take the power $A$ with $A\le u_0<8A$. Then
$$
 C\ge A>U/(8(7m+4)),\qquad A\ge512,\qquad 7A\ge7m+4,
$$
by $m\ge18$. On $[A,8A)$ delete the leading clock unit, giving coefficient 3. The lemma bounds the peak by $48A$, below the next allowance $7\cdot8A$. Iterate through the successive powers ending with $A=C$, stopping at $u=7C$. The same bound applies to each new portion, and verifies $y<56C$ by first crossing. Thus $x_T\le8C+48C=7T$. This completes the induction. $\square$
