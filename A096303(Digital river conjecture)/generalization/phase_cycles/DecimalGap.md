# A larger fixed pivot on the decimal lagging clock

Write $F(x)=x+s_{10}(x)$. This note provides the intermediate bound for the second starting scale in [DecimalSeed](DecimalSeed.md). We use both fixed pivots of [DecimalLag](DecimalLag.md).

**Lemma.** Put $P=10^6$. Allow a nonnegative comparison, with starts or restarts of size at most 40000, satisfying
$$
 v_{j+1}\le F(v_j)+1-s(j),\qquad v_j-j\equiv3(-1)^j\pmod9 .
$$
Suppose $v_j<j$ on all present inputs $j\equiv2\bmod10$. At every $N=10^a$, $a\ge6$, reached by the comparison we have $v_N\le P-5000$.

## 1. Initial gap

At the last $10^5$ clocks before $P$, subtract $9\cdot10^5$ from both clock and state. At translated clock 2 a nonnegative excess is impossible by strict lag there and the residue 5. Every subsequent entry from below has size at most 45 by the digit bound at $9\cdot10^5-1$, and fresh initial inputs are below the pivot. The translated comparison has unchanged phase and lag tests. DecimalLag at depth 5 gives $v_P\le9\cdot10^5+2\cdot10^4$ if present.

## 2. The excess

Assume the gap at $N=10^a$ and write $j=N+t$, $0\le t<9N$. Then $s(j)=1+s(t)$. While below $P$, the increases in the first 103 steps are at most $54-s(t)$, a total of $4656$. Thus no crossing occurs through local clock 103, also allowing fresh starts.

On its nonnegative portions $z=v-P$ satisfies
$$
 z'\le F(z)+1-s(t),\qquad z-t\equiv3(-1)^t .
$$
A crossing gives $z'\le53-s(t)$ since $F(P-1)=P+53$. For the first two short comparisons allow the larger of the two upper outputs at every clock by using
$$
 z'\le\max(52,F(z))+c-s(i),\qquad z-i+c-1\equiv3(-1)^i .
$$
If the state is absent, use just the 52 term. The arithmetic uses the greatest permitted input below the ceiling, then rounds the output down to the next residue as in [DecimalForward](DecimalForward.md). All entries are below 1000, where $F$ is nondecreasing on a residue class.

| Clocks $i$ | $c$ | Initial ceiling | Upper outputs after each units digit 9 | Peak |
|---|---:|---:|---|---:|
|103 through 199|1|absent|68, 105, 106, 89, 90, 91, 83, 84, 76, 50|122|
|0 through 99|$-1$|70|105, 106, 89, 90, 91, 83, 84, 76, 50, 33|122|

For the first row the input at 103 may be treated as absent because no crossing has yet occurred. On successive blocks $t=100q+i$ for $q=2,\ldots,9$ the coefficient is $1-q\le-1$. Subtract $q-2$ from the state, using $F(z+\delta)\le F(z)+2\delta$ and treating a crossing from below $\delta=q-2$ as an injection. This preserves the phase in the second row. The output is thus at most 40 and the peak at most 129. At clock 1000 the excess is at most 40.

Through clock 1032 the excess stays below 1000 since $54+32\cdot27<1000$, including fresh crossings. Now apply the fixed pivot 1000 of DecimalLag to $z$ on clock $t$, using its single test at 1032 and entries at most 54. This gives
$$
 v_j\le P+1130
$$
up to the next power. The argument is also valid on a partial run, using the first violation of this bound to justify $s(P+z)=1+s(z)$.

## 3. Restoring the gap

For the final 470 updates before $10N$ put $j=10N-1-u$ and $y=P-1-v$. We begin with $y\ge-1131$ and have $y\equiv u+3(-1)^u\bmod9$. The lower comparison is
$$
 y'\ge
 \begin{cases}
 F(y)+8-s(u),&y\ge0,\\
 y+61-s(-1-y)-s(u),&y<0 .
 \end{cases} \tag{1}
$$
In fact the constants before the cost are $9(a+1-6)-1$ and $9(a+1)-2$, respectively. The minimum occurs at $a=6$.

Starting at $-1131$, round each lower bound up to the prescribed residue, then take the least right side of (1) on that residue. On each available sign only the first six admissible inputs are needed. A gain of 54 in the input covers any variation in digit sum below $P$, and the negative inputs have $-1-y\le1130$. Fresh starts give $y\ge P-1-40000$ and cannot lower these bounds. Here are the consecutive results after groups of ten steps.

| Steps through | Lower bounds |
|---:|---|
|100|$-804,-445,-59$, 39, 119, 208, 297, 323, 349, 420|
|200|473, 553, 678, 812, 955, 1071, 1178, 1222, 1248, 1319|
|300|1408, 1497, 1622, 1765, 1944, 2078, 2212, 2238, 2318, 2407|
|400|2505, 2621, 2782, 2970, 3095, 3238, 3417, 3515, 3631, 3765|
|470|3944, 4078, 4212, 4355, 4534, 4758, 5009|

Thus $y\ge5009$ at $10N$, proving the next gap and the lemma. $\square$
