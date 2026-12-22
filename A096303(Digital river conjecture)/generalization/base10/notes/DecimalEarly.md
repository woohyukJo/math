# Early passage at coefficient five in decimal

Write $s=s_{10}$, $F(x)=x+s(x)$, $P=10^h$, $Q=P/10$, $R=P/100$. For
$$
 x'=F(x)+a-s(i),\qquad 3\nmid x-i+a-1 \tag{1}
$$
we prove that at $a=5$ a clock-zero input at least $R-9h-o(h)$ reaches $P$ by clock $2Q$ for all sufficiently large $h$. No negative input occurs before the hit.

We adapt the transfers of [EightEarly](../../base08/notes/EightEarly.md). The [finite verifier](verify_decimal_early.py) checks the numerical starting cases.

## 1. Two-step recovery

Use the unrestricted reverse notation $R_c(H)$ from [UnitExit](UnitExit.md). For $K=9m$, $m\ge2$, the peak $R_{-12}(K)$ has a ceiling $V<10^m$ from which an input $r\le V$ with
$$
 r'\le F(r)-K-10+s(j),\qquad j=0,1
$$
becomes negative within these two steps. For $m\le111$ the function `ceilings` takes a decreasing clock word of length 1000 with floor $K$ at coefficient $-12$, using at each step the greatest $F$ below or at the preceding ceiling. Take its peak $V$ and start a second copy at $V$ to check the same bound. This gives the full bound by concatenation since other high prefixes only lower the coefficient. Then check the two post-boundary updates with the same upper envelope.

For $K>1000$ put $b=10^p\le K<10b$. For $K\ge2b$ round up to a multiple of $b$, and otherwise to a multiple of $b/10$. The resulting pivot $T$ is at most $1.5K$ with digit sum at most 10. The excess has coefficient at most $-2$ and floor at most $9(p+1)$ by $F(T-1)$. Hence $V\le1.5K+b/4$ by (1) of UnitExit. All digit sums through this bound are at most $9(p+2)$, and $2(K+10-9(p+2))-1>1.75K$. This proves the recovery estimate.

## 2. Coefficient six

At $a=6$ from a nonnegative input at clock 0, 1 or 2 we obtain $10T$ by clock $T+2$ for every positive multiple $T$ of 100. Use targets $10C$ with $100\mid C$. Start an ordinary block at clock $C-100+2$ with position at least $10(C-100)$. The earlier two possible starting clocks for the first block give nonnegative states at 2.

In local coordinates on the ordinary block a lower comparison begins at height zero and clock 2. At clock $t$ minimize $F$ over inputs above or at the current lower bound in the prescribed residue and add $6-s(t)$. The minimum need be tested only through the first candidate value of $F$. The prefixes cancel through the first 100 clocks, and at 100, 101 subadditivity of the clock digit sum preserves the lower inequality. The local phase still doubles. Here are the first crossings of 1000, indexed by the residue $x-t+5$ at clock 2.

| Residue | 1 | 2 | 4 | 5 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|
| Clock |98|101|99|101|101|102|
| Value |1003|1003|1002|1009|1016|1017|

As in the moving-target proof of EightEarly, a fall below $10C$ before or at clock $C+2$ can be caused by a higher digit. Take the highest differing digit $m+1$ of $x$ and $10i$ on the falling input. For $i<C$ one has $m\ge2$ since $C$ is aligned at 100 and within 100 of $i$. For $i=C,C+1$ a fall from $[10C,10C+1000)$ is impossible by prefix addition, so again $m\ge2$. Let $D$ be the next multiple of $10^m$ after $i$. Then $\nu_{10}(D)=m$, $D\ge C$, and $x=10D+z$ with $s(x)=s(D)+s(z)$. The new deficit is
$$
 0\le10D-1-x'=9m-8-F(z)-s(D-1-i).
$$
Adopt $10D$ as target. Before clock $D$ a continuing deficit $r=10D-1-x$ updates by $F(r)-15-s(D-1-i)$, then at $D+j$ by $F(r)-9m-14+s(j)$. Section 1 gives recovery by $D+2$, with all states in the required digit range. Repeat on any further fall. The new target is below $10T$ before the stopping event since the falling input had already reached it. From a target maintained through its clock plus two advance the target clock by 100. This completes the argument.

## 3. Transfers at coefficient five

Let $m=h-2\ge4$, $K=9m$. The following are the clock and position pairs used for recovery.

| $I/R$ | $J/R$ | Local coefficient $b$ | Reverse subtraction $D$ |
|---:|---:|---:|---:|
|3|10|3|12|
|11|20|5|14|
|14|30|3|12|
|1|10|5|14|
|4|20|3|12|

Suppose $J$ has been attained between the preceding multiple of $Q$ and $I$, inclusive. Each subsequent fall below $J$ enters $r=J-1-x\ge0$ at most at $K$, by the height bound $s(I-1)-6-s(J)$. Indeed $s(i)=s(I-1)-s(I-1-i)$ in the indicated interval and the falling input is less than $J+R$ since the loss is $O(h)$. The rules for $r<R$ are
$$
 r'=F(r)-D-s(I-1-i),\qquad
 r'=F(r)-K-8-b+s(j)
$$
before $I$ and at $I+j$ respectively. Here $D=5+s(J-1)-s(I-1)$ and $b=5+s(J)-s(I)$. Section 1 validates the range and gives a nonnegative excess by local clock 2. Until a prefix carry, subtracting $J,I$ gives (1) at coefficient $b$ on that excess, preserving the unit condition. When $b=3$ the input at local clock $j\le2$ is at least $j-1$, since at 2 a zero input would violate the unit condition. Hence Section 1 of [DecimalGate](DecimalGate.md) gives the required $7R$ or $6R$ by the next multiple of $Q$.

For $(I/R,J/R)=(10,17),(20,36),(10,26)$ use an attainment in the last $7R$ steps before or at $I$. Here $s(I-1)-s(J-1)=2$, giving reverse coefficient $-3$. Entries are at most $K+10$ and the deficit stays below $R$ by the reverse bounds in Section 2 of UnitExit, applied with its $H=9(m+2)$ and ceiling on $1+R_{-2}(H-4)$. In particular $x_I\ge J-R$.

## 4. Induction

At $a=5$ we first show that every nonnegative input at clock 0, 1 or 2 reaches $P$ by $3Q$ for $h\ge5$. At $h=5$ use the scalar minimum of Section 2 at coefficient 5 from zero at clock 2. In the same phase order at that clock the verifier gives first crossings at 17001 with values $100006,100008,100012,100005,100000,100002$.

For larger $h$ apply induction at scale $Q$ to obtain $Q$ by $3R$. Transfer by the first row to obtain $17R$ by $Q$, hence $x_Q\ge16R$. Above $11R$ at clock $Q$ the coefficient is 6. Section 2 forces the remaining $9R$ to $20R$ by local clock $9R/10+2<R$.

At $11R$ transfer by the second row and apply induction at scale $Q$ to the excess over $20R$, reaching $30R$ by $14R$. The third row gives $36R$ by $2Q$, hence $x_{2Q}\ge35R$. Above $3Q$ at this clock use coefficient 6 for the remaining $7Q$, which takes at most $7Q/10+2<Q$. The position shifts $11R,3Q$ permit the indicated increments without a prefix carry on any input before the respective target. All clock additions likewise fit. An intermediate target already attained at the prescribed comparison start needs no additional step.

Finally start above the lower bound in the opening assertion. Below $R$ the deficit $R-1-x$ begins at most at $K+o(K)$ and updates by $F(r)-K-5+s(i)$, so recovery takes at most two steps. Above $R$ the coefficient is 6 until reaching $Q$, giving that level by $R$. Use the fourth transfer and the induction claim at scale $Q$ to obtain $2Q$ by $4R$. The last row gives $26R$ by $Q$, hence $x_Q\ge25R$. Above $2Q$ at this clock use coefficient 6 up to $P$. The remaining $8Q$ take at most $8Q/10+2<Q$, which proves the theorem. $\square$
