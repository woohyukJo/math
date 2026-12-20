# How much lag is forced at a power of ten?

Write $F(x)=x+s(x)$ in decimal. This note gives a one-sided comparison. Both the congruence and an inequality are needed:
$$
 v_{j+1}\le F(v_j)+1-s(j),\qquad v_j-j\equiv3(-1)^j\pmod9. \tag{1}
$$
As in [the forward bound](DecimalForward.md), values are nonnegative and a path may start or restart at any time with an input not exceeding a stated floor. A negative output ends the path.

**Lag bound.** Let $n\ge5$ and allow the floor $9(n+2)$. Suppose that
$$
 v_j<j\qquad\text{at all present clocks }j\equiv2\pmod {10}. \tag{2}
$$
Then $v_{10^n}\le 2\cdot10^{n-1}$ if present. In fact for $5\le n\le100$ only the single clock $j=10032$ is needed, and the upper bound then improves to 10130 even with floor 1000.

The reason for the particular final digit in (2) is that a path with coefficient zero and phase 6 can be put on this clock by advancing its index by one. At the corresponding original clock, with units digit 1, [the decimal exit theorem](DecimalDiagonal.md) is available.

## 1. The fixed pivot 10000

Put $B=10000$. We prove $v_j\le B+130$ from $B+32$ onwards, assuming $v_{B+32}<B+32$ if present, with all fresh entries at most 1000. If the path started later, only the new entries are used. For $z=v-B\ge0$ we use the comparison
$$
 z'\le\max(34,F(z))+2-s(j),\qquad z\equiv j-1+3(-1)^j .
$$
Indeed a crossing from below is at most $36-s(j)$ since $F(B-1)=B+35$. Use only this injection when $z$ was negative.

Write $j=100q+t$. When $s(q)\ge2$ this is the short comparison in Section 1 of the forward bound with $l=s(q)-2$. The blocks with $s(q)=1$ begin at $10^a$. We show that at local time 32 the excess is absent or at most 26. This holds at $a=4$ by the hypothesis and the residue. For any such block the following upper path then applies from $t=32$ through 99. It uses $\max(34,F(z))+1-s(t)$ rounded down to the next allowed residue. The arithmetic is on a single residue below 1000, exactly as in the forward bound.

| Inputs $t$ | Output ceilings |
|---|---|
|32–39|30, 28, 32, 30, 25, 23, 18, 16|
|40–49|29, 36, 40, 38, 42, 40, 35, 33, 28, 26|
|50–59|30, 28, 32, 30, 25, 23, 18, 16, 20, 18|
|60–69|22, 20, 24, 22, 17, 24, 19, 17, 21, 19|
|70–79|23, 21, 25, 23, 18, 16, 20, 18, 13, 11|
|80–89|24, 22, 17, 24, 19, 17, 21, 19, 14, 12|
|90–99|25, 23, 18, 16, 20, 18, 13, 11, 15, 13|

A block with $s(q)=2$ follows either weight 1 or weight at least 3, so its entry is at most $\max(13,23)$ and its output at most 50. A block of weight at least 3 receives at most 50 and returns at most 23. All the peaks are at most 130. It remains to justify the first 32 steps at each later power.

## 2. The last hundred steps before a power

Let $a\ge5$ and suppose the preceding bounds hold up to the last hundred clocks before $10^a$. In this part put $j=10^a-1-u$, $r=B-1-v$. Initially $r\ge-131$ and $r\equiv u+3(-1)^u$. At a fresh start $r\ge8999$. On either sign the following lower update holds:
$$
 r'\ge
 \begin{cases}
 r+36-s(-1-r)+8-s(u),&r<0,\\
 F(r)+8-s(u),&r\ge0 .
 \end{cases} \tag{3}
$$
The coefficient 8 is $9(a-4)-1$ at its smallest. At a negative input, the lower expression comes from $s(B+(-1-r))=1+s(-1-r)$.

Here are the lower displacements given by (3). The first row begins by rounding $-131$ up to the input residue. For nonnegative inputs below 1000 use the least admissible input. At a negative lower bound also try the least nonnegative admissible input. These suffice since the two functions before the cost are nondecreasing separately on each residue in these ranges. Inputs at least 1000 cannot improve any of the listed minima since $1000+8-s(u)\ge990$ and $s(u)\le9$ on the last row.

| $u$ decreasing | Output lower bounds |
|---|---|
|99–90|$-114,-85,-62,-33,-2$, 9, 14, 16, 21, 23|
|89–80|19, 21, 17, 19, 24, 26, 31, 33, 38, 49|
|79–70|54, 56, 61, 63, 68, 79, 93, 104, 109, 120|
|69–60|116, 118, 123, 125, 130, 132, 137, 148, 162, 173|
|59–50|178, 189, 203, 205, 210, 212, 217, 228, 242, 253|
|49–40|258, 269, 283, 294, 308, 319, 333, 344, 358, 378|
|39–30|392, 403, 408, 419, 433, 444, 458, 478, 501, 512|
|29–20|517, 528, 542, 553, 567, 587, 610, 621, 635, 655|
|19–10|669, 689, 712, 723, 737, 757, 780, 800, 814, 834|
|9–2|848, 868, 891, 911, 925, 945, 968, 997|

For $u=1,0$ the lower bound 997 persists by (3). Hence $v_{10^a}\le B-998$. While below $B$, each of the first 32 increments is at most $36-s(t)$. These bounds are nonnegative and total
$$
 32\cdot36-3\cdot45-30-7=980.
$$
Thus there is no crossing through local time 32. The estimate at the fixed pivot follows by induction through the powers of ten.

## 3. Larger exponents

For $n\ge101$ use strong induction. Write $Q=10^{n-1}$, $M=10^{n-2}$. On the final $M$ clocks before $Q$, subtract $9M$ from clock and state. At local clock 2 a present excess is impossible by (2) and (1), since it would be below 2 and congruent to 5. From there, all nonnegative excesses start by crossing from below, with size at most $9(n-2)$ by the digit bound at $9M-1$. The translated inequality is again (1), the phase is unchanged, and the lag test is unchanged. By induction at depth $n-2$,
$$
 v_Q\le 9M+M/5=Q-4M/5 .
$$
An absent path or a new entry only improves this estimate.

For the next nine blocks write $j=dQ+t$, $1\le d\le9$. While $z=v-Q\ge0$,
$$
 z'\le F(z)+2-d-s(t),\qquad z-t+1-d\equiv3(-1)^t .
$$
Every entry from below is at most $9(n-1)$. Put $r=\max(3,\lceil\log_{10}(9n)\rceil)$ and use $a,L$ of the forward bound. Then $(9n+1)10^L<4M/5$ and $2\cdot10^a<Q$, by $r\le2+\log_{10}n$ and $n\ge101$. In the first block the preceding gap delays every entry beyond $10^L$. The late-entry bound for coefficient 1 and phase 3 applies and returns the excess to at most $10^r$ at $2Q$. The other eight blocks have nonpositive coefficient and preserve this endpoint bound. Thus $v_{10Q}\le Q+10^r\le2Q$. This proves the lag bound. $\square$
