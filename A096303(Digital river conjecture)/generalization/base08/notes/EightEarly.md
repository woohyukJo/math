# Early passage on the octal comparison cycle 1, 2, 4

Let $s=s_8$, $F(x)=x+s(x)$, $A=\{1,2,4\}$. Use
$$
 x'=F(x)+a-s(i),\qquad x-i+a-1\in A\bmod7. \tag{1}
$$
Write $P=8^h$, $Q=P/8$, $R=Q/8$. For $a=3$ we prove that any clock-zero start at least $R-7h-o(h)$ reaches $P$ by clock $2Q$ for all sufficiently large $h$, without an intervening negative value. The structure is that of [SevenEarly](../../base07/notes/SevenEarly.md), with different numerical estimates. Use the [lower verifier](verify_eight_early.py) for the finite rows.

## 1. Recovery from a fall

For $m\ge2$ put $K=7m$. The decreasing word of coefficient $-7$ with floor $K$ has a peak bound $V<8^m$ such that an input $r\le V$ to
$$
 r'\le F(r)-K-7+s(j),\qquad j=0,1,\ldots
$$
becomes negative within three steps. For $m\le73$ the function `reverse` uses a word of length 4096. Starting at $K$ take its peak $V$, then verify the same ceiling on the word from $V$. At every step take the maximum of $F$ over all nonnegative inputs up to the current bound before adding the coefficient and cost and restoring the floor. Thus the bound concatenates as in [EightExit](EightExit.md), Section 1. Two post-boundary steps suffice in these cases.

For larger $m$ put $8^p\le K<8^{p+1}$ and round $K$ up to a multiple $T$ of $8^p$. Then $T\le2K$, $s(T)\le7$. The excess above $T$ has coefficient at most zero with entries at most $7(p+1)$ by the maximum at $T-1$. Use EightExit's bound on $R_0(7(p+1))$, namely 162 for $3\le p\le8$, and $8^{p-1}$ thereafter. The peak is at most $2.32K$ with digit sums at most $7(p+1)+1$. Thus three steps suffice since
$$
 3(K+7-7(p+1)-1)-3>2.32K .
$$

## 2. Coefficient four

For a nonnegative input at clock $0,\ldots,4$ and $64\mid T$, $T>0$, the state at coefficient 4 reaches $8T$ by clock $T+4$. Work with targets $8C$ where $64\mid C$. At clock $C-64+j$ with $0\le j\le4$ and $x\ge8(C-64)$, the ordinary step to target $8C$ has a lower calculation of length at most $68-j$. Until attainment use the local position $y=x-8(C-64)$ and clock $t=i-C+64$. Through clock 63 the prefixes cancel. At $t=64,\ldots,67$ the local clock cost after subtracting its prefix is at most $s(t)$ since adding 1 to the high prefix increases its sum by at most 1. The residue calculation remains exact modulo 7.

Start with lower bound zero at $t=j$. Take the minimum of $F(y)$ over $y$ above or equal to the bound in the prescribed residue, then add $4-s(t)$. The next residue uses the doubled phase. It suffices to check up to the first candidate value of $F$. The function `lower` verifies positivity of the lower trajectory after entry and attainment of 512 by time 68.

A fall below $8C$ before or upon arrival at $C+4$ may require moving the target. For $i<C$ the highest differing digit of $8i,x$ at a fall has position $l+1$ with $l\ge\nu_8(C)\ge2$. For $i=C,\ldots,C+3$ a fall from $[8C,8C+512)$ is impossible by prefix addition. Thus here too $l\ge2$. For the next multiple $D$ of $8^l$ above $i$ one has $D\ge C$, $\nu_8(D)=l$, $x=8D+z$ with $s(x)=s(D)+s(z)$. The deficit to the new target is
$$
 0\le 8D-1-x'=7l-6-F(z)-s(D-1-i).
$$
While still below that level the deficit $r$ updates before $D$ by $F(r)-11-s(D-1-i)$ and from $D$ by $F(r)-7l-10+s(i-D)$. Section 1 gives recovery by $D+3$, and keeps the deficit below $8^l$ so the digit identities apply. On a further fall repeat the procedure. Each new target is below $8T$ before the stopping event since the falling input was already at least the new target. At or above the current target at its clock plus four, advance the target clock by 64. This proves the assertion by advancing time, with no negative state.

## 3. Coefficient-three transfers

For the induction let $m=h-2\ge4$, $K=7m$ so $R=8^m$. The table lists a clock $I$, a position $J$ and the local comparison coefficient $b$ above that position.

| $I/R$ | $J/R$ | $b$ | $D$ |
|---:|---:|---:|---:|
|3|8|1|8|
|9|16|3|10|
|12|24|1|8|
|1|8|3|10|
|4|16|1|8|

Suppose $J$ has been attained at a clock from $Q\lfloor I/Q\rfloor$ through $I$. Every fall below $J$ from that attainment until $I$ enters $r=J-1-x\ge0$ at most at $K$. Indeed the falling input has $x-J<R$ since a single loss is at most $K+O(1)$, and $s(x)\ge s(J)$. Before $I$ use $s(i)=s(I-1)-s(I-1-i)$. Then
$$
 r'=F(r)-D-s(I-1-i),\qquad D=3+s(J-1)-s(I-1).
$$
After $I$, at local clock $j$, the continuing update is $F(r)-K-6-b+s(j)$ where $b=3+s(J)-s(I)$. Section 1 therefore gives $x\ge J$ at some $I+j$ with $0\le j\le3$. In particular $r<R$ while the deficit is present.

On nonnegative excesses the local coefficient is $b$ until a carry in either translated prefix. At $b=1$ use the aligned exit test of EightExit for the remaining $5R$ or $4R$ clocks to the next multiple of $Q$. A short local negative exit at clock $t$ has deficit $r$ and the next local value is $K+5+b-F(r)-s(t)$, at least the repair allowance in that test. Thus the corresponding position increment $5R$ or $4R$ is attained by that next clock boundary. No prefix carry occurs on the inputs before the target.

We also use the three pairs $(I/R,J/R)=(8,13),(16,28),(8,20)$ after an attainment in the last $5R$ clocks through $I$. Here $s(I-1)-s(J-1)=2$. A fall injects at most $K+7$ and the reverse coefficient on the deficit is $-1$. The bounds of EightExit at the next multiple of 7 covering $K+7$ give a peak below $R$, since for $m=4$ the ceiling is 105 and for $m\ge5$ even $9(K+7)<8^m$. Thus $x_I\ge J-R$.

## 4. Induction at coefficient three

First take a nonnegative input at clock $0,\ldots,3$. We claim a hit of $P$ by $3Q$ for every $h\ge5$, with no earlier negative value. At $h=5$ the scalar lower calculation of Section 2 with coefficient 3 in place of 4 reaches 32768 by clock 7171 in every case. This is included in the verifier.

For the induction apply the claim to $Q$, giving a hit by $3R$. The first transfer gives $13R$ by $Q$ and hence $x_Q\ge12R$. Subtract $9R$ from position and $Q$ from clock. The local coefficient is 4 until reaching $16R$. Section 2 gives the remaining $7R$ by local clock $7R/8+4<R$. Transfer at $9R$ above $16R$ and apply the induction claim on the excess to reach $24R$ by $12R$. The third transfer now gives $28R$ by $2Q$, hence $x_{2Q}\ge27R$. Above $3Q$ at that clock the coefficient is 4, so Section 2 reaches the remaining $5Q$ by local clock $5Q/8+4<Q$. All these intervals fit within the indicated digit prefixes. If an intermediate target has already been reached at the prescribed start of a comparison use that very input.

Finally take clock zero with $x\ge R-7h-o(h)$. While below $R$ the deficit updates by $F(r)-K-3+s(i)$, so recovery occurs within two steps from $K+o(K)$. Above $R$ we have coefficient 4 up to $Q$. Thus $Q$ is attained by $R$. Use the fourth transfer and the induction claim at scale $Q$ to reach $2Q$ by $4R$. The last transfer gives $20R$ by $Q$ and $x_Q\ge19R$. The excess over $2Q$ has coefficient 4 and reaches $6Q$ by local clock $6Q/8+4<Q$. This proves the asserted early passage. $\square$
