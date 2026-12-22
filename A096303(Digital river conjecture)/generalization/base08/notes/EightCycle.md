# The octal cycle 3, 6, 5

Let $s=s_8$, $F(x)=x+s(x)$, $T_e=F+e$ with $e$ a fixed nonnegative integer. A meeting allows different iteration counts.

**Theorem (proof candidate).** All nonnegative starts with $x+e\bmod7\in\{3,6,5\}$ form a single meeting class. Thus this label and the [zero label](../../zero_cycle/notes/AlignedZero.md) are settled within this argument. It does not identify the three phases of the remaining label $(1,2,4)$.

We use the placement $a=1$ in [EightTerminal](EightTerminal.md). The proof uses finite calculations in that note and in [EightExit](EightExit.md), [EightGate](EightGate.md), [EightEarly](EightEarly.md) and [EightWindow](EightWindow.md). The [lower verifier](verify_eight_early.py) also checks the short lag test below. The structure follows [SevenMeeting](../../base07/notes/SevenMeeting.md). The different first passages and the three-way terminal meeting are specific to this radix.

## 1. Four physical blocks

Write $H=7h$, $P=8^h$, $Q=P/8$, $R=P/64$, $L=P/512$, $B=8^4$. The four prefixes $M-3,M-2,M-1,M$ of width $P^2$ have drifts $P-H-c$ for $c=4,3,2,1$ respectively. Take $N$ of least value for its prescribed sum in EightTerminal. Its length and the number of trailing zeros of $M+1$ are $O(P)$. Consequently any start below $(M-4)P^2$ first reaches that cutoff with overshoot less than $P^2$ for sufficiently large levels. The drift on that preceding block is $P-H-5$, so the overshoot into block 4 is at most $P+H$.

In the current block use the relative position $Z=(i+1)P-1-w$ with clock initially zero and rule
$$
 W=\begin{cases}
 F(w)+c-s(i),&w\ge0,\\
 w+H+c-s(-1-w)-s(i+1),&w<0 .
 \end{cases}
$$
If $W\ge P$ repeat the input clock with new value $W-P$ of size $O(H)$. Otherwise advance one clock with value $W$. The comparison residue $w-i+c-1\equiv-(Z+P-H-c)$ belongs to $A=\{1,2,4\}$ and doubles each step. It is this negation that selects the physical cycle in the theorem.

As in EightGate, on negative portions $-1-w$ has reverse coefficient $-c$ and stays at most $H+o(H)$ by [AnyStride](../../all_bases/notes/comparison/AnyStride.md). A first arrival at $i=P-1$ with $w<0$ has this small offset. Otherwise the arrival offset at $i=P$ is $P-1-w_P$, and if $w_P<0$ the last nonnegative input gives the same upper allowance above $P$. All arguments through clock $P$ below stop at a prior small arrival if necessary.

We use these observations.

* After any repetition at $i\ge(c-1)Q+\delta P$ with fixed $\delta>0$, all subsequent nonnegative heights are polynomial in $h$. In the rest of the length-$Q$ interval containing $(c-1)Q$ the local coefficient is 1 with entries delayed by at least $\delta P$. Divide that part into aligned power blocks of polynomial length as in EightGate, Section 4, so all used prefixes are nonzero. On the other intervals the coefficient is already nonpositive. The floor bounds of EightExit apply. Thus after such a repetition no further one occurs, and the arrival offset is small or $P-o(P)$ to $P+H+o(H)$.
* Once $J=bS$ is attained, $1\le b\le7$, with $S=Q$ or $R$, the state stays at least $J-H-o(H)$ up to the next repetition. We use this through clock $P$ for $Q$, through $Q$ for $R$. Every new deficit $r=J-1-w\ge0$ is at most $H+O(1)$ at entry. When $r<S$ its rule is $F(r)-7\log_8 S-(b-1)-c+s(i)$. Complement the clock below $8S$ and apply AnyStride with fixed reverse coefficient. This proves the bound and validates $r<S$.
* At $i=(c-1)Q$ the local coefficient is 1. At $i=Q$ in block 3 it is 2. If no repetition occurs in the remaining interval, a nonnegative input forces attainment of the remaining clock length by its end, by EightExit, Section 1, or EightGate, Section 1, respectively. A negative input of magnitude at most $H+o(H)$ gives a nonnegative input at local clock 1 or a negative input of size $o(H)$, hence a large positive one at 2. The same tests apply. The targets are multiples of $B$ and the clock prefixes add without a carry.

## 2. Lag without an aligned crossing

On the ordinary local clock $u$ at coefficient 1 and phase set $A$, consider a single nonnegative portion with an arbitrary starting clock. Say that it avoids aligned crossings through $T$ if for every positive multiple $D\le T$ of $B$ there is no input or output at least $D$ at any clock in $[D-8^{\nu_8(D)},D]$ while present. In particular at the beginning of this interval a state already above $D$ is excluded.

For $T=8^n$, $n\ge5$, an initial entry of size at most $7n$ avoiding these crossings has endpoint at most $T/2$ if present. For $5\le n\le20$ allow even 140. The function `lag` checks by backward propagation that any entry up to 140 at any clock of the first $B$ inputs, remaining in $[0,B)$ up to clock $B$, gives endpoint at most 140. On $B\le u<8B$, subtract $B$ from the clock. The coefficient becomes zero and the scalar upper test with floor 140 gives peak at most 1200 and end at most 140. This also covers new entries on this interval. All subsequent blocks of length $8B$ use EightExit, Section 2, by deleting their nonzero prefix.

For $n\ge21$ set $Y=T/8$, $Z=Y/8$. In the last $Z$ steps before $Y$ subtract $7Z$ from clock and position. An excess is absent initially by the exclusion at $7Z$. A fresh original entry cannot reach the pivot, and crossings from below inject at most $7(n-2)$ by $F(7Z-1)$ and the prefix cost 7. On an uninterrupted nonnegative excess the aligned crossing exclusions persist since all translated multiples of $B$ still correspond to multiples of $B$. Until the target $Y$ the translation is exact. At a translated boundary $D\le Z$ the original boundary $7Z+D$ has order at least $\nu_8(D)$, so the stronger condition is inherited. The base argument remains valid. Applying induction to the last portion gives $w_Y\le Y-Z/2$ in the original coordinates.

From $Y$ to $2Y$ the excess over $Y$ has coefficient 1. Its first entry is delayed by at least $Z/(2(7n+1))$ steps because gains below the pivot are at most $7n+1$. Later intervals of length $Y$ have coefficients at most zero on this excess. Use $p=\max(3,\lceil\log_8(7n)\rceil)$ in EightExit, Section 2. The length $8^{2p+10}$ is below that delay since $2(7n+1)8^{2p+10}<8^{n-2}$ for $n\ge21$. Subdividing the first interval into these blocks removes a nonzero prefix at every used input. Entries above $Y$ have size at most $7n$. Hence the peak of the excess is below $2\cdot8^{p+4}<Y$ and the endpoint is below $T/2$. This proves the claim. The same conclusion for sufficiently large $n$ permits any prescribed polynomial initial bound in $n$, since the top induction step only needs it below $7Z$ and below $Y-Z/2$ on later entries.

## 3. A gap at clock $Q$

In block 4 consider $3R\le i\le Q$, keeping just the suffix from the last repetition in $[3R,Q)$ if there is one. On this suffix the ordinary coefficient on clock $t=i-3R$ is 1. If $R$ is attained, retention gives $w_Q\ge R-H-o(H)$. Suppose it is not.

Use the five intervals $jR\le t<(j+1)R$, $0\le j\le4$, with local clock $u=t-jR$. The excess $z=w-jL$, while nonnegative, has coefficient 1 by digit addition up to target $(8-j)L$. Entries from below have size $O(H)$, as does any initial reset. A present nonnegative excess at $u=0$ would force the target by EightExit. Moreover all aligned crossings of Section 2 through $L$ are excluded. Indeed reaching $D$ in its waiting interval would force the target by that same test, and the comparison is exact up to that target. It would remain nonnegative until then, contradicting absence of a hit of $R$.

Hence $z_L\le L/2$ if present. On clocks $L$ to $2L$, the excess over $L$ in this last comparison has local coefficient 1 and entries delayed by at least $L/O(h)$ by the gap and the bound on gains. The later length-$L$ intervals have nonpositive coefficients on that excess. The same long-block estimate as in Section 2 bounds its peak by a polynomial. Thus $w\le(j+1)L+o(P)$ at the end of each interval where the suffix is present. In particular at the first arrival at clock $Q$,
$$
 w_Q\ge R-H-o(H)\qquad\text{or}\qquad w_Q\le5L+o(P).
$$

## 4. The final transfers

On $i=Q+t$ the coefficient in block 4 is 3 until the end. In the smaller case [EightWindow](EightWindow.md) rules out a repetition through input index $3Q+\delta P$, with $\delta=8^{-6}$. In the larger case [EightEarly](EightEarly.md) gives a repetition by input index $3Q-1$, and EightWindow on its reset rules out a further repetition through $3Q+\delta P$. Each new nonnegative input from below is small and also qualifies. Thus no repetition occurs from $3Q$ through $3Q+\delta P$. A later one gives a small or near-$P$ arrival. Otherwise the fresh clock at $3Q$ gives attainment of $5Q$ by $P$ and retention applies. The arrival in block 3 is therefore in
$$
 [0,3Q+H+o(H)]\quad\text{or}\quad[P-o(P),P+H+o(H)] .
$$

In the first case $w_0\ge5Q-1-H-o(H)$. The deficit to $5Q$ below this level updates by $F(r)-H+s(i)$, so the level is reached within two steps. Above it the local coefficient is 8. EightGate, Section 1, gives attainment of $P$ by $3Q/8<Q$. Starting at the reset, EightWindow rules out another repetition through $2Q+\delta P$. In the second case EightWindow applies immediately on all nonnegative portions. Thus no repetition occurs from $Q$ through $2Q+\delta P$. A later one gives the late-reset conclusion. Otherwise the fresh clock at $Q$ gives attainment of $7Q$ by $P$, and retention gives the required lower bound at $P$.

The offsets into block 2 lie in $[0,Q+7H]$ or $[P-o(P),P+H+o(H)]$. By EightGate, EightExit and EightTerminal all these paths meet. Taking $l$ large enough to cover any two fixed starts proves the theorem. The modular obstruction excludes every other label from this class. $\square$
