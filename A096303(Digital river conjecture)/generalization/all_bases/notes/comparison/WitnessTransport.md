# Moving the short witness between rotation orbits

Keep the notation of [LowerTerminal](LowerTerminal.md). On the stable negative cycle of length $\ell$, double a phase to advance from orbit $\mathcal P_i$ to $\mathcal P_{i+1}$, with indices modulo $g$ as in [RecordRuns](../rivers/RecordRuns.md). Here $g$ is the largest divisor of $\ell$ supported on primes dividing $b$. Put
$$
                   d=\gcd(b,\ell)=\gcd(b,g),\qquad L=\log b.
$$
If orbit $r$ is active, i.e. it has an early record at $c_r$, then for every integer $q$ with $0\le q<b^{\lceil\log_2 b\rceil}$,
$$
                        \boxed{c_{r-q}\le c_r+s_b(q)+2.} \tag{1}
$$
Whenever the right side is at most $C$, all the signed arrival and table conclusions of LowerTerminal, Sections 1–2, hold on orbit $r-q$ from that coefficient through $C$. The delay $q$ can be larger than the lead of the available record.

Consequently the estimate of [NearPhaseCount](../rivers/NearPhaseCount.md) holds with
$$
            \delta'=U-\tfrac12+\frac{\log(2d)+\log L}{L} \tag{2}
$$
in place of its $\delta$ when $\delta'$ is sufficiently small. This removes the higher powers of common prime factors from the order restriction.

## 1. A delayed short witness

Take $q$ in (1), $r$ active, $a'=c_r+s_b(q)$ and $a=a'+2\le C$. Write $s=s_b$, $D=b-1$ and
$$
 l=\lceil\log_b(q+1)\rceil,\quad W=b^2+b^{b+3},\qquad
           k=\left\lfloor\frac{W}{100D b^l}\right\rfloor,
                       \quad S=b^k,\quad K=Dk .
$$
Thus $l\le\lceil\log_2 b\rceil$, $K\sim b^{b+3-l}/100$ and $k\ge2(\log b)^{35}$ for sufficiently large $b$. For each normalized input $p\in\mathcal P_{r-q}$ apply [FiniteMesh, Section 3](FiniteMesh.md) to $2^q p$. Delay the resulting witness by $q$ in time, leaving the positions unchanged. It satisfies the upper rule at $a'$ because $s(i+q)\le s(i)+s(q)$, and its new normalized phase is $p$ since $q\equiv s(q)\pmod D$.

Use the witness through the earlier of its delayed hit and clock $tS$ for its target $tS$. If the hit was later, then
$$
                       U(tS)\ge tS-q\big(D(k+1)+|c_r|\big)
                                      \ge tS-W/20 . \tag{3}
$$
In fact every original gain up to the hit was at most $D(k+1)+|c_r|$ and at most $q$ original steps were lost. The shortened witness starts below $(V+1)S/b$ in the notation of FiniteMesh and its entry height is at most $K+3b$. It is present up to the specified stop, since $V=o(b)$, $q=o(S/b)$ and there are whole cells up to the target.

## 2. Uniformity of the changed mesh

Apply the proof of [TwoUnitTransfer](TwoUnitTransfer.md) with the preceding witnesses. The comparison gap is two, with the same tracking radius $W$. We detail the changes, since the earlier mesh fixed the ratio $K/W$.

* At a starting level $B$ of order $n\ge k$ put $K_B=Dn$, using the ambient order at zero. In (3) of TwoUnitTransfer use $R_B=2b\max(2W,2K_B)$. This permits twice the earlier floor in the reverse estimate, with $a'$ in the allowed coefficient range. Every waiting rule there is unchanged. In particular these radii are below half the respective digit ranges uniformly in $n\ge k$.
* The new ratio $R_B/K_B$ is at most $500 b^{l+1}$ for large $b$. In the recovery argument use $I=\lceil2000 b^{l+1}\rceil$ in place of $500b$. For $i\le2I$ the sum of $s(i)$, the digit costs of a deficit at most $R_B$, and $|a|+1$ is $o(K_B)$ uniformly in $n\ge k$. Indeed the digit length of $R_B$ is $O(b+\log_b(2+K_B))$ and $K_B\ge K$. Thus recovery by $I$ holds, also for an initial clock one or two.
* For fresh negative entries through local clock $(V+1)S/b$ use the pivot
$$
                     Y=\left(\left\lceil K/b^{b+2-l}\right\rceil+2\right)b^{b+2-l}.
$$
It exceeds $K+O(b)$, is $(1+o(1))K$ and has digit sum at most $b/50$. The coefficient on its excess is at most $-D-a+V+2+s(Y)$, still below the ceiling threshold. As in TwoUnitTransfer this keeps fresh deficits below $2K$. The position of a witness which has already started and has to wait until $I$ is at most $2K$ by the digit bound, since $Ib^2=o(K)$. Thus attachment at the later of the initial witness clock and $I$ has distance at most $4K<W$.
* The translated comparison of Section 3 there uses the same prefix inequality until an actual crossing of a matched level. At a delayed witness stop (3) the remaining distance is at most $W+W/20<2W$ if there was no earlier crossing. This is within the enlarged waiting allowance. In particular one can start at the next level even if the short witness itself was truncated.

Thus the signed comparison at $a$ attains $E-O_b(1)$ by clock $E$ on the simple levels of LowerTerminal. Retention, the change to still larger coefficients, and the common finite table use precisely Sections 1–2 there. If $c_{r-q}>a$, an unboosted signed start at clock zero of bounded nonnegative height would supply an ordinary portion from height $O_b(h)$ reaching $P-O_b(1)$. This contradicts the small bound of [FirstUnitCoefficient, (6)](FirstUnitCoefficient.md). This proves (1) when $a\le C$. Otherwise it follows from $c_{r-q}\le C$.

## 3. The cost of choosing the orbit

Put $g_0=g$ and for $g_i>1$ set
$$
             d_i=\gcd(b,g_i),\qquad g_{i+1}=g_i/d_i.
$$
All $d_i$ are between two and $d$ and there are at most $\lceil\log_2 b\rceil$ of them. Every class modulo $g$ has an expansion $\sum_i u_i b^i$ with $0\le u_i<d_i$. Indeed, given a residue $a_i$ modulo $g_i$, use $u_i=a_i\bmod d_i$ and solve
$$
              (b/d_i)a_{i+1}\equiv(a_i-u_i)/d_i\pmod{g_{i+1}} .
$$
The multiplier is invertible by the definition of $d_i$. For $g=1$ use the empty expansion. Hence the cost of moving from any one active orbit to any other orbit is at most
$$
                2+M,\qquad M=\sum_i(d_i-1)\le (d-1)\lceil\log_2 b\rceil .
$$

If there are no active orbits the label already coalesces by RecordRuns. Otherwise let $c_*$ be the minimum $c_r$ among active ones and use the reference
$$
                             A=\min(C,c_*+M+2).
$$
For $A<C$ the preceding transport supplies the signed table and arrival properties of LowerTerminal on **every** orbit. In particular every $c_r\le A$. The delay and entrance arguments of Sections 3–4 of that note require just these properties. To obtain (5) there for an exceptional repetition we may use the original two-unit proof on the post-repetition orbit: it has to be active, by [RecordLaunches, Section 4](RecordLaunches.md). Indeed a miss tag at the translated clock forces the left arrival, and a small entry or fresh crossing is covered by FirstUnitCoefficient as in RecordRuns. This reasoning uses only $A\ge c_r$ and the original upper margins. The same restriction to active orbits holds if $A=C$.

Thus every actual exceptional repetition uses an orbit with $A-c_r\le M+2$. In the proof of NearPhaseCount, the repetition in block three must be before $(M+5)Q$. With $\epsilon=100\delta'$ the time exclusion there still exceeds $M+6$, since $M+6=O(dL)$ and $\delta' L\ge\log(2d)+\log L$. In particular $M=o(\epsilon b)$ for sufficiently small $\delta'$. The count in its Sections 2–3 applies without any further change, proving (2). $\square$

The [integer checks](verify_witness_transport.py) test the congruences for the delay, the choice of digits and the truncated target allowance. The estimates concern a single comparison cycle, even when its number of high-clock orbits is large.
