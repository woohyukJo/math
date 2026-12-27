# A logarithmic lower error by subdivision from the right

Take $b\ge3$, $D=b-1$, $s=s_b$ and the exact comparison
$$
                   x(t+1)=x(t)+s(x(t))+a-s(t)                      \tag{1}
$$
on nonnegative states with unit clocks. Use an allowed set of normalized phases preserved by sufficiently high power clock translations as in [CriticalSpeed, Section 5](CriticalSpeed.md). Let $V=b^v$ for a fixed integer $v$.

**Theorem.** In each of the two cases below, any fixed infinite path which has a terminal record of the indicated type at every sufficiently large power satisfies
$$
                        \boxed{\qquad
                  x(t)=Vt+O_b(\log(2+t)) .\qquad}                   \tag{2}
$$
The constants can depend on the comparison and initial path.

1. Take $a=a_*$, the first coefficient of macroscopic growth for the **exact** rule, and $V$ its fastest limiting speed. Use the records from [ExactAttainment, (6)](ExactAttainment.md). In particular (2) applies to every continuation in Section 4 of that note.
2. In every sufficiently large base take $a=c$ on one minimal rotation orbit, the first exact unit-speed coefficient of [FirstUnitCoefficient](FirstUnitCoefficient.md), and $V=1$. The records there suffice even when $c>a_*$. In particular (2) improves the cubic logarithmic error for every continuing path in that note.

These two applications use the same three facts. Write $S=b^r$, $L=VS$, always at sufficiently large $r$.

* From any fixed start the upper error is $O_b(\log(2+t))$. This is [LogarithmicError](LogarithmicError.md) in the first case and the upper estimate in FirstUnitCoefficient, Section 1, in the second.
* A nonnegative portion of (1) entering with height $O_b(r)$ at clock $t_0\ge r^3$ has peak below $L/2$ through clock $S$, for each fixed implied constant. In the first case use [ExactAttainment, (4)](ExactAttainment.md) with a fixed fraction of $V$. In the second case the late estimate of FirstUnitCoefficient, (5), bounds the peak by $3(c-a_0)S/b+O_b(r)$, below $S/2$ since $C-a_0=o(b)$ with $C$ the raised coefficient and $a_0$ the full ordered threshold. The delay exceeds the required constant times the square of the entry bound.
* From entry at any clock with height at most $r^{12}$, first hits of $L$ by $S$ have bounded leads and overshoots. Misses at $S$ of deficit $L-1-x(S)\le r^5$ have bounded deficits. These are the stabilized records of the cited notes. Their proofs and their indefinite continuations precede any use of (2).

## 1. A subdivision step

Suppose the path is present on $[B,bB]$, $B=b^n$, and
$$
       x(t)\le Vt+C_0n\quad(B\le t\le bB),\qquad
       x(t)\ge Vt-C_0n\quad(t=B,bB).                                \tag{3}
$$
Here $C_0$ is fixed. In the two applications (3) holds at all sufficiently high orders, since a bounded miss gives the lower bound immediately and only boundedly many steps of size $O_b(n)$ separate a recorded hit from its cut.

Choose $C_1$ so large that on this interval each step has magnitude at most $C_1 n$, and $C_1>C_0$. This uses the upper bound in (3). We prove, for constants $C_2>C_1$ and $C_3$ sufficiently large, at all aligned points $I$ of every mesh $S=b^r$ with $C_3 n\le VS\le VB$,
$$
                              x(I)\ge VI-C_2 n .                    \tag{4}
$$
Choose $C_2$ larger also than $2$ and $C_1$ times one plus the fixed bound on the leads in the third fact, and then take $C_3>10C_2$. Start with the endpoints in (3). In the first division the interior points are $qB$ with $2\le q<b$. In each later division use an aligned parent of length $bS$ with the bounds already proved at its endpoints.

At every new interior point put $I=qS$, $Y=qL$, so $b\nmid q$. Suppose
$$
                               x(I)<Y-r^5 .                         \tag{5}
$$
In the following cell, every crossing of $Y$ requires at least a constant times $r^4$ local steps and has excess $O_b(r)$. Indeed a jump from below $Y-L$ is at most $C_1n<L/4$. On the last passage inside $[Y-L,Y)$, at $t=I+i$, $0\le i<S$, we have
$$
 \begin{split}
        s(x)&=s(q-1)+s(x-Y+L),\\
        s(t)&=s(q)+s(i),\qquad s(q-1)=s(q)-1.
 \end{split}                                                       \tag{6}
$$
Thus gains in this strip are $O_b(r)$, including the crossing step. A start inside has the gap (5), and after an entry from below the strip the gap is at least $3L/4>r^5$. This proves the delay assertion for the first crossing and the entry bound for all of them.

On every nonnegative portion of the excess above $Y$ until it reaches $L$, the rule in $i$ is (1) with the same coefficient and an allowed phase. Therefore the second fact gives $x(I+S)\le Y+L/2$. This restores (5) at the next interior point if present. Propagate to the right end of the parent, where the gap $L/2$ would contradict (4). For the first division use the right endpoint of (3). Hence no new interior point satisfies (5).

## 2. Keeping the same bound at all depths

The estimate $Y-x(I)\le r^5$ is enough for (4) if $r^5\le C_2 n$. Otherwise
$$
                    r^{12}\ \ge\ (C_2 n)^{12/5}>C_1 n
$$
for large $n$. Use the preceding cell of length $S$ ending at $I$, and take the last nonnegative portion above the preceding pivot $Y-L$ through the endpoint. This portion exists since $r^5<L/2$. The inherited excess at its beginning is at most $C_0 n$ by (3), or a fresh crossing has height at most $C_1 n$. The translated comparison is exact up to the first local hit of $L$, with matching prefixes of equal weight. In particular it now fits the third fact.

A miss gives bounded deficit since it is within $r^5$ of the target. A hit has bounded lead, so the actual position at $I$ is at least $Y-C_2 n$ by the step bound in (3). This proves (4) also in this case. The argument gives **one common allowance** $C_2 n$ for every old and new point. An error given only as a fraction of the parent length would not suffice for repeated subdivision next to an old endpoint.

## 3. Between the last grid points

Take the least $S$ with $VS\ge C_3 n$. In each cell $[I,I+S]$ at $I=qS$, $Y=qL$, any negative excess has deficit $d=Y-1-x$. It begins at most at $C_2 n$ by (4) or at most at $C_1n$ by a new fall. While $0\le d<L$, its rule at $I+i$ is
$$
          d'=F(d)+1-a-D(v+\nu_b(q))-s(S-1-i)
                      \le F(d)+1-a-Dv-s(S-1-i).                   \tag{7}
$$
Indeed the spatial pivot has order $r+v+\nu_b(q)$ and both prefixes have weight $s(q)$. The [decreasing-clock estimate](AnyStride.md) gives $d\le C_2 n+o_b(n)<L$ at fixed base. This validates the chart even at old endpoints of high order. Thus throughout the cell
$$
                     x(t)\ge Vt-L-C_2n-o_b(n).
$$
Since $L<b C_3 n$ this proves (2). $\square$

The [integer checks](verify_exact_attainment.py) include (6), (7) at regular and high pivots, and the choice between the two bounds in Section 2.
