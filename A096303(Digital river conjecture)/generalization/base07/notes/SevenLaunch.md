# A delayed row repetition from small positive offsets in base seven

Let $s=s_7$, $F(x)=x+s(x)$, $T_d=F+d$. In [SevenFirstMeeting](SevenFirstMeeting.md) the two starting offsets are about a seventh of the drift. Here we obtain a different family with offsets of order the square of the number of digits of the drift. The comparison makes its different decisions at the first active coefficient of [SevenHand](SevenHand.md).

**Theorem.** There is an explicit sequence $h\to\infty$. Write
$$
 H=6h,\quad P=7^h,\quad d=P-H-1,\quad B=P^2 .
$$
There are starts $X,X+2$, with $X\equiv2\bmod6$ and $X\sim H^2$, such that under $T_d$ one of the two repeats a row and the other does not, through the clock interval $[0,P)$. The start repeating a row makes its first arrival at or above $B$ at time $P+1$, with offset $O(H)$. Either member of the pair can be prescribed as the one repeating a row, by taking a subsequence.

At the common time $P+1$, under the unchanged drift $d$ the distance between the two orbits is at least $(6/7-o(1))P$. For every fixed $e\ge0$, one can translate the starting pair by a multiple of $B$ so that the true $T_e$-orbits meet with one extra step on the side that repeats a row.

This theorem arranges the future of the chosen starts. It leaves open whether the two starting positions can represent all orbits from earlier positions.

## 1. A short interval of interchangeable inputs

Take the sequence $(K,U,c)$ of [SevenDelay](SevenDelay.md) from $(36,397,5)$, after at least one lift. Write $J=7^{K/6}$. Use the signed rule
$$
 v'=\begin{cases}
 F(v)+1-s(t),& v\ge0,\\
 v+K-s(-1-v)-s(t),& v<0,
 \end{cases}\qquad t'=t+1 . \tag{1}
$$
For each $\delta\in\{-36,-30,\ldots,0\}$ the pair of inputs $v_0=-1-u$ with $u=U+\delta,U+2+\delta$ has the same respective outcomes as $U,U+2$. The first $12$ inputs are negative, and the two paths separately agree with the old ones at step $12$. This follows from the low-digit chain in Section 3 of SevenFirstMeeting. The copy in SevenDelay starts with the same high prefix and the same $K$, so these agreements occur before either path could have a checkpoint. In particular the bounds on the failed path at all tested powers and the time bound on the successful path are unchanged.

We need a further inverse step that compensates for the difference between the cost $s(t)$ in (1) and the cost $s(t+1)$ in a physical negative branch.

**Lemma.** For the given $U$ there exist $Z,C$ with
$$
 Z\equiv2\bmod6,\quad C=s(Z)-2\equiv0\bmod6,\quad
 F(Z)-C=Z+2,\quad F(Z+2)-C=Z,
$$
and $Z+C-1=U+\delta$ for one of the seven allowed $\delta$.

**Proof.** List the $Z\ge0$ congruent to 2 modulo 6 whose addition of 2 has exactly one carry in base seven. These are $42j+20,42j+26$, omitting a candidate if its next digit is 6. Indeed the units digit must be 6 or 5, respectively. At each retained candidate $s(Z+2)=s(Z)-4$.

Consecutive retained candidates have differences $6,36,42$. To check this, the quotients on division by 7 at consecutive *unfiltered* candidates increase by 1 or 5, so two consecutive omissions are impossible. For differences 6 and 36 the upward change of $F$ is at most 42 by subadditivity. For a difference of 42 one intermediate candidate was omitted. If the lower candidate has units digit 6, its next digit is 5, and if it has units digit 5 its next digit is 1. In both cases adding $42=6\cdot7$ has a carry, so again the upward change of $F$ is at most 42.

The list of $F(Z)-3$ tends to infinity, lies in residue 1 modulo 6 and has upward jumps at most 42. The first value at least $U-36$ is therefore at most $U$. This proves the lemma since $F(Z)-3=Z+C-1$. $\square$

In particular $Z=U+O(\log U)$ and $C=O(\log U)$. The bounds $0<Z<Z+2<J$ hold at the levels in use.

## 2. Embedding the signed decision into a row

Set
$$
 H=J+K+C-1,\qquad h=H/6,\qquad X=(J-1)J+Z. \tag{2}
$$
These are integers by the lemma and $J\equiv1\bmod6$. In particular $X\sim H^2$. For a local start $x=X$ or $X+2$ write $X_n=T_d^n(x)$ and initially set $y_i=X_i-iP$. While $0\le y_i<P$ the rule is
$$
 y_{i+1}=F(y_i)+s(i)-H-1 .
$$
For $0\le i<J$ put $y_i=(J-1-i)J+z_i$, with $z_0=Z$ or $Z+2$. Then $s(J-1-i)+s(i)=K$ gives
$$
 z_{i+1}=F(z_i)-C.
$$
The lemma makes this an exact two-cycle. In particular $y_J=-J+z_J$ and $z_J$ is the other member.

Use the row index $i$ with
$$
 X_{i+1}=(i+1)P-1-w_i .
$$
From $i=J-1$ the rules as long as $-P<w_i<P$ are
$$
 w_{i+1}=\begin{cases}
 F(w_i)+1-s(i),&w_i\ge0,\\
 w_i+H+1-s(-1-w_i)-s(i+1),&w_i<0 .
 \end{cases} \tag{3}
$$
A first output $w_a\ge P$ is a row repetition. It is then written at index $a-1$ with new value $w_a-P$, so the physical step count exceeds $i+1$ by one. The formula for the next update is again (3) with the new index. The phase before the first repetition satisfies $w_i-i\equiv-(X_{i+1}+d)\bmod6$ and has the form $(-1)^ip$ with $p=2$ or 4. The new phase after a repetition is again one of the same two.

We have $w_{J-1}=J-1-z_J$, and therefore
$$
 w_J=J-F(z_J)=J-1-u,\qquad u=U+\delta\ \text{or}\ U+2+\delta.
$$
In input order $X,X+2$ the corresponding $u$ are in the order displayed, since $z_J$ is interchanged. For $0\le t<J$ the variable $w_{J+t}-J$ thus follows (1) starting at $-1-u$ as long as it lies in $[-J,J)$. This is the exact translation (4) of SevenDelay.

For clarity on the duration, let $A$ be the first power tested at the present level in SevenDelay, so $3K\le A\le7K$. The copy lasts through $A$ or through a first checkpoint, since $1+U+2+KA<J$ as in that proof. A checkpoint of the lower process gives $w_{J+t}\ge J+t$ by $t\le A$. By SevenHand this forces a crossing of $P$ by clock $P$.

For the other path, $w_{J+A}-J\le A/2$. From $A$ to $J$ apply Section 1 of SevenDelay to the nonnegative portions of $w_{J+t}-J$ on clock $t$. Crossings from $0\le w<J$ enter at height at most $K$. Entries from $w<0$ give height at most $H-J=K+C-1\le A/2$ for large levels. Hence $w_{J+t}<J+t$ and $w_{2J}\le3J/2$. Apply the same test to $w$ at $2J$ with power $J$ and multiplier 2. Entries from below are at most $H\le3J/2$. This gives strict lag through $7J$, then at all larger clocks, with the half bound at powers from $7J$. In particular
$$
 w_{P-1},w_P\le P/7+o(P). \tag{4}
$$
The claim on (3) here only needs clocks through $P$. To check the lower end of its range use $y=-1-w_i\ge0$ when $w_i<0$. At $i+1<P$ its update is $F(y)-1-s(P-2-i)$, with entries $O(H)$ from above. The reverse bound in [AnyStride](../../all_bases/notes/comparison/AnyStride.md) gives $y=O(H)$, and the possible last input $i+1=P$ gives the same bound. Thus (3) remains valid up to the indicated stopping rules.

## 3. The row that repeats

For the successful path let $a$ be the first crossing clock. In fact $a\le P-2$. A first crossing at $P$ would require $w_{P-1}=P-1$, excluded by the phase. At $P-1$ it would require $w_{P-2}=P-1$, also excluded since the displacement 1 is odd. These requirements follow by inserting $P-l$ in the first line of (3), using $s(P-l)=H-s(l-1)$, while a negative input cannot cross. The crossing is late compared with every polynomial in $h$, since the gains on the nonnegative branch are at most $H+1$ and all entries have size $O(H)$.

After the repetition write
$$
 X_{i+2}=(i+1)P-1-\widetilde w_i,\qquad
 \widetilde w_{a-1}=w_a-P\in[0,H+1].
$$
All nonnegative portions through $i=P-1$ are polynomially bounded in $h$ by the late-entry estimate of SevenHand, Section 3. All negative portions have magnitude $O(H)$ by the reverse estimate just used. This excludes a second repetition and verifies the coordinate ranges.

On the last polynomially many indices, with their number chosen larger than $h$ times the peak bound on the nonnegative side, an old nonnegative portion cannot persist. Indeed the costs are at least $H-O(\log h)$. Any new nonnegative entry there has size $O(\log h)$ and produces a negative output on the next step. If the repetition occurs in this segment, its entry satisfies $\widetilde w_{a-1}\le H-s(a-1)=O(\log h)$ by the maximum of $F$ below $P$. Since $a\le P-2$, this also has time to leave the nonnegative branch. A negative input at $i=P-2$ gives $\widetilde w_{P-1}\le0$ since $s(P-1)=H$. Equality would give $X_{P+1}=B-1$ of shifted residue zero, which is excluded. Thus
$$
 X_{P+1}=B+u_*,\qquad 0\le u_*=O(H).
$$
At time $P$ this path is still below $B$ by the same size bounds. For the path without repetition the position at time $P+1$ is $B+P-1-w_P$. This proves the common-time separation on the unmodified local trajectories by (4).

## 4. A choice of prefix in either case

Use $w$ for the path without a repetition. Both paths are below $B$ through time $P-1$ by the coordinate bounds and strict increase. Choose a prefix $M$ with $s(M)+e=d$. We now specify this choice more precisely. On the first block of width $B$ the true $T_e$-paths from $MB+X,MB+X+2$ are translates of the local $T_d$-paths up to their first arrival at the upper boundary.

*Suppose $w_{P-1}\ge 2H$.* The path without a repetition is below $B$ at time $P$. At time $P+1$ it has offset $v_*=P-1-w_P$ with $w_P\ge H+1$ by (3). Consequently
$$
 e<d'=v_*-F(u_*)\le d+1
$$
at large levels by (4). Exactly as in [SevenFirstMeeting](SevenFirstMeeting.md), Section 2, the residue gives $d'\equiv d+1\bmod6$. Take $M=N7^\tau-1$ with $\tau=(d+1-d')/6$ and $N$ of sum $d'-e$ and nonzero units digit. The next step of the repeating path gives the position of the other path at time $P+1$.

*Suppose $w_{P-1}<2H$.* Keep the next block at drift $d+1$. At assigned row $P$ use the two signed offsets $u_*$ and $-1-w_{P-1}$ from $B$. They are $O(H)$ and occur at times $P+1$ and $P$, respectively. The second may still be below the boundary. With row $i=P+j$ and position $iP+y$, for $0\le j<P$ the next signed offset is
$$
 y'=\begin{cases}
 F(y)-H+s(j),&y\ge0,\\
 y+s(j-1)-s(-1-y),&y<0,\ j\ge1,\\
 y+H-1-s(-1-y),&y<0,\ j=0 .
 \end{cases}
$$
The last case uses the old block. The nonnegative portions are $O(H)$ by the reverse estimate with clock $P-1-j$. The negative portions with $j\ge1$ have $-1-y$ following coefficient zero on clock $j-1$ and remain polynomial in $h$ by SevenHand. The phase condition is inherited from the true position since in this chart $-1-y-(j-1)-1\equiv-(iP+y+d)\bmod6$. Entries into either portion have size $O(H)$. Thus there is no further change of row count. On the last polynomial number of steps a negative input gains $H-O(\log h)$ and a new negative input is $O(\log h)$ in magnitude. A nonnegative last input gives $F(y)\ge0$. Both offsets at $2B$ are consequently nonnegative and $O(H)$.

Since the step counts differ by one and the original shifted residues double to each other, the two offsets at $2B$ agree modulo 3. Choose $d''$ in $[\lfloor P/3\rfloor,2\lfloor P/3\rfloor)$, $d''\equiv d+2\bmod6$, by [PowerDrift](../../all_bases/notes/rivers/PowerDrift.md) to merge all such offsets in each residue at equal times. With
$$
 \tau=(d+2-d'')/6,\qquad M=N7^\tau-2,
$$
take $N$ of digit sum $d''-e$ and nonzero units digit. Since $\tau\ge1$, the three successive prefix sums after adding $e$ are $d,d+1,d''$ as required. The choice works independently of the offsets, and the extra $O(P^{1/4096})$ steps fit in the next block of width $B$ by the same digit bound as in [DirectEnding](../../all_bases/notes/common/DirectEnding.md). It follows that the repeating path takes exactly one more step to the meeting. This proves the theorem. $\square$

The construction starts close to the left end of the first block, but its offsets are of order $H^2$ and have particular digits. An arbitrary arrival of size $O(H)$ cannot be substituted into (2).
