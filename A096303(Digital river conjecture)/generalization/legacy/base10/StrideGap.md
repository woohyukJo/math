# The fixed gap for the even clock

> **Historical note.** This even-clock lag estimate supports [StrideSeed](StrideSeed.md). The current construction uses the ordinary clock in [DecimalPassage](../../notes/base10/DecimalPassage.md).

Use $s=s_{10}$, $F(x)=x+s(x)$ and the even input clock $t=2i$. This is the one intermediate estimate needed in [StrideSeed](StrideSeed.md).

**Lemma.** Set $P=10^5$. In the comparison
$$
 v'\le F(v)+2-s(t),\qquad v-t\equiv 2^{t/2}p\bmod9,\qquad p\in A=\{1,4,7\},
$$
assume $v<t$ at all inputs with $t\equiv0,2,4\bmod10$ and allow fresh starts of size at most 40000 at any clock. Then $v<P$ at each power $N=10^n$, $n\ge5$, if present.

In fact the absence of a nonnegative excess over $P$ lasts through clock $N+60$. To initialize this assertion at $N=P$, translate both clock and position by 90000 on the last 10000 even clock units before $P$. The excess starts absent, has entries of size at most 36 from below, and has the same lag tests in phase set $A$. By part 4 of [StrideForward](../../notes/base10/StrideForward.md) at depth 4, $v_P\le95000$. In the following 30 updates an increment is at most 47 before crossing, which proves the initial assertion.

## 1. Propagating a peak

Write $t=N+j$ with even $0\le j<9N$ and put $p'=4p\bmod9$. The excess $z=v-P$ while nonnegative has phase $p'$ and coefficient two in clock $j$. A crossing gives at most $45-s(j)$ by $G(P-1)=P+44$. Thus from absence at 60 use the injection comparison with $\max(43,F(z))+2-s(j)$, taking only the 43 term when absent. With the scalar rule of StrideForward the successive ten-update ceilings are

| $p'$ | Ends through clock 300 | Peak |
|---:|---|---:|
|1|42, 23, 103, 120, 101, 91, 90, 152, 205, 195, 203, 193|212|
|4|27, 26, 97, 114, 122, 103, 93, 128, 181, 207, 197, 187|211|
|7|30, 20, 82, 99, 107, 97, 87, 113, 130, 111, 92, 82|132|

For $300\le j<1000$, translate the local clock by 300 and $z$ by 200. A nonnegative new excess has coefficient at most one, using $s(300+l)=3+s(l)$ and $s(200+w)\le2+s(w)$. Its phase is still in $A$. Initial entries into $z$ are below 200, and crossings of 200 satisfy row I of StrideForward by $G(199)=218$. At local clock 700 that row gives at most 240, hence $z\le440$ at $j=1000$.

On each remaining segment $j=D+l$, $D=10^a\ge1000$, $0\le l<9D$, the coefficient on $z$ is one and the phase stays in $A$. Fresh entries are bounded by 45. Starting up to 440, Section 2 of StrideForward gives peak 1341 and return to 188 at the next power. Truncate at $j=9N$ if necessary. Consequently $v\le P+1341$ throughout, including any portion used to justify the comparison up to a first violation.

## 2. Restoring the gap

Put $y=P-1-v$. On $t=10N-2-2u$, $u=169,\ldots,0$, the input residue and lower update are
$$
 y\equiv2u+1-2^{-1-u}p',\qquad
 y'\ge\begin{cases}
 F(y)+6-s(2u),&y\ge0,\\
 y+50-s(-1-y)-s(2u),&y<0 .
 \end{cases}
$$
Indeed $s(t)=9(n+1)-1-s(2u)$ so the constants are at least $9(n+1-5)-3$ and $9(n+1)-4$. Also $2^{10N/2}p\equiv p'$.

Start from $y\ge-1342$, round up to the indicated residue, and use the smallest right side on that residue. On each available sign it suffices to try the first six inputs since the digit sums are at most 45. A fresh original start has $y\ge59999$, so cannot reduce the bounds. These are the lower outputs after groups of ten updates.

| $p'$ | Through clock $10N$ |
|---:|---|
|1|-1062, -800, -619, -384, -104, 41, 123, 115, 116, 162, 244, 344, 417, 517, 635, 771, 952|
|4|-1047, -794, -595, -369, -80, 29, 111, 112, 113, 159, 268, 404, 459, 568, 704, 840, 1021|
|7|-1041, -770, -571, -327, -29, 35, 135, 127, 155, 237, 346, 482, 537, 646, 782, 936, 1072|

On $t=10N+2j$, $j=0,\ldots,29$, continue from the last bounds on the positive side. Now
$$
 y\equiv-1-2j-2^jp',\qquad y'\ge F(y)-46+s(2j).
$$
The same rule gives the following positive bounds throughout, shown after ten updates at a time.

| $p'$ | Through clock $10N+60$ |
|---:|---|
|1|710, 450, 190|
|4|770, 528, 259|
|7|803, 561, 310|

This proves the assertion at the next power. $\square$
