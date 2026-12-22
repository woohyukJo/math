# Decimal return with coefficient one

We continue [the exit argument](DecimalExit.md) and write $F(x)=x+s_{10}(x)$. Here
$$
 v_{i+1}=F(v_i)+1-s(i),\qquad v_i-i\equiv p(-1)^i\pmod9,
 \qquad p=3\ \text{or}\ 6.
$$

**Theorem.** At any clock $i$ with $i\le v_i<E=d10^n$, $1\le d\le9$, a phase-3 path reaches $E$ by clock $E$ without a negative value. The same is true for phase 6 if $i\le2$ or $i\ge8$.

The endpoint statements mean that a value at least $E$ occurs. The time of the first such value need not be $E$ itself.

**Proof.** There is no equality at a checkpoint $v_i\ge i$. At highest differing position zero the gap doubles. At position one use the reflection lemma in [Returns.md](../../all_bases/notes/comparison/Returns.md), with $m=3$. The only loss outside its hypotheses is $(i,v_i)=(7,10)$ in phase 6. It is excluded from the proposed starting clocks. Indeed to arrive there, the values at clocks $6,5,4,3$ must respectively be $12,8,10,6$, by taking preimages under $F$. The preceding input would have $F(v_2)=7$, which is impossible.

At a loss of order $k\ge2$ use $i=C-u$, $v_i=C+z$, $H=9k$, $r=C-v$ as in the exit argument. Now the first displacement is $H-2-F(z)-s(u-1)$. Stop at any new checkpoint. Until $C$ the remaining inputs are below the clock and have $r>0$. For $j=u-1$ decreasing, $x=r-1$ obeys
$$
 x'=F(x)-1-s(j),\qquad x\equiv j+p(-1)^j .
$$
Its first injection is at most $H-3-s(j)$. At $p=6$ this is the comparison $A_{-1}(H-2)$, bounded by $1+A_0(H-2)$ by subtracting 1 from the state. At $p=3$ use $s(j+1)\le s(j)+1$ and translate the clock to $j+1$. This gives exactly the phase of $A_0(H-2)$. Thus $r$ is bounded by the right side of (7) in the exit argument, increased by at most 1. All positive displacements are below $10^k$.

At $C+j$, $j\ge0$, use
$$
 r'=\begin{cases}
 r-s(-r)-1+s(j),&r\le0,\\
 r+s(r-1)-H+s(j),&r>0 .
 \end{cases}
$$
Here $r+j\equiv-p(-1)^j$. While $r>0$ the monotone bounds on one residue below 1000 give these upper trajectories.

| $k$ | $p=3$ | $p=6$ |
|---|---|---|
|2|24, 11, $-5$|30, 23, 10, 3, $-10$|
|3|78, 65, 49, 36, 20, 7, $-9$|84, 68, 55, 39, 26, 10, $-3$|
|4 through 13|168, 146, 121, 90, 74, 52, 27, 5, $-20$|174, 149, 127, 102, 71, 46, 24, $-1$|

For $k\ge14$ the same ten-step digit bounds as in the exit argument suffice, since the decrement is improved by 1 at each step and the initial bound increased by at most 1.

It remains to consider $-j<r\le0$ at $j\le10$. All possible pairs occur on the left or inside the following chains, by the congruence. A chain stops at a positive displacement or a checkpoint.
$$
\begin{array}{ll}
p=3:&(3,0)\to(4,2),\\
 &(5,-2)\to(6,0)\to(7,5),\\
 &(7,-4)\to(8,-2)\to(9,3),\\
 &(9,-6)\to(10,-4)\to(11,-8)\to(12,-15),\\[2pt]
p=6:&(4,-1)\to(5,1),\\
 &(6,-3)\to(7,-1)\to(8,4),\\
 &(8,-5)\to(9,-3)\to(10,2),\\
 &(10,-7)\to(11,-14).
\end{array}
$$
At $k\ge3$ each displayed positive displacement gives a checkpoint in one step. At $k=2$ the first nonpositive displacement is by $j=2$ or $4$ respectively. Only $(4,-1)$ needs a further calculation, and $(5,1)$ then gives $(6,-12)$. These steps stay inside the adjacent blocks before recovery. The same increasing-checkpoint argument proves the theorem. $\square$

**More starting clocks for coefficient zero.** In the phase-6 theorem of [DecimalExit.md](DecimalExit.md), the restriction $i_0\le2$ can be replaced by $i_0\bmod10\in\{0,1,2\}$. The sole use of the restriction is that, for every later putative exception at $C-3$, the path must already be present at $C-8$. These three final digits guarantee that inequality.
