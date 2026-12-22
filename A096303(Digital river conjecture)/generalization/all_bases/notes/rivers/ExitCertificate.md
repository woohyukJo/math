# A finite exit certificate and its range

Fix $b\ge2$, $D=b-1$, $m$ the odd part of $D$, $s=s_b$ and $T_d(x)=x+s(x)+d$. The label of a permitted start is the cycle of $x+d\bmod m$ under doubling. Meeting permits different numbers of steps.

This note gives a single finite test for every base and a large, explicit **finite** range of validity for each successful test. The uniform computation in Section 3 is independent of the proofs in small bases. It does not classify any further base on its whole infinite domain.

## 1. Certificate

Take $d\ge1$, $k\ge1$, and put $Q=b^k$, $J=d+Dk$. Require $Q\ge J$. For $0\le x<J$ let $f_{d,k}(x)$ be the first position at or above $Q$ on its $T_d$ trajectory, minus $Q$. Every value lies in $[0,J)$ by the maximum step bound below $Q$. The test for a given label is that $f_{d,k}$ be constant on the inputs of this label.

Use the extremal integers of [SparseBoundary, Section 1](SparseBoundary.md),
$$
 M_0=0,\qquad M_t=M_{t-1}+b^{\lfloor(M_{t-1}+t+1)/D\rfloor}\quad(t\ge1).
$$
We use $s(M_t)=t$ and $v+s(v)\le M_t+t$ for $0\le v\le M_t$.

**Proposition.** If the test succeeds for a label, then for every $0\le e<d$, all permitted starts at drift $e$ of that label up to and including
$$
 Y=(b M_{d-e-1}+1)Q \tag{1}
$$
meet. If the test succeeds for all labels, the full meeting equivalence holds on this range. With $b$ fixed, success at unbounded $d$ for each label, with arbitrary admissible $k$ and possibly different sequences, suffices for the conjecture for all drifts in that base.

**Proof.** Let $M=M_{d-e-1}$ and $U=bM+1$. Then $s(U)+e=d$, $s(U-1)+e=d-1$. The final digit 1 avoids an ambiguity at the top of the entry interval when a prefix ends in zeros. We claim the first offset at $Y=UQ$ is always strictly less than $J$.

For a last point $vQ+r$ below $Y$, $0\le r<Q$, the next point minus $Y$ is at most
$$
 -(U-v-1)Q-1+s(v)+e+Dk .
$$
For $v=U-1$ this is at most $J-2$. For $v<U-1$ write $v=bw+z$, $0\le z<b$, $p=M-w\ge1$. Then
$$
 s(v)+e\le p+d-1+D,\qquad U-v-1=bp-z\ge p .
$$
The bound becomes at most $J+D-2-p(Q-1)<J$, since $Q\ge b$. An initial point $Y$ itself gives offset zero. All earlier permitted starts reach the cut since their trajectories increase strictly.

Throughout the block of width $Q$, including the update which exits, the map at drift $e$ is exactly $Y+T_d(x)$ on $Y+x$. Also $Y+e\equiv d\bmod m$. Thus the test gives a common visit no later in position than $Y+Q+J-1$. Different labels cannot meet since shifted residues double. For any fixed starts and $e$, unbounded $d$ eventually makes (1) large enough. $\square$

The same bound holds with the number of distinct exits for a label as an upper bound on the number of represented classes of that label when the test gives more than one exit. The integer $M_{d-e-1}$ is specified symbolically. As $d-e$ grows its iterated logarithm is $d-e+O_b(1)$ by SparseBoundary.

## 2. Computing the full vector without scanning $Q$ positions

Take $a$ least with $b^a\ge J$. For level $i$ from $a$ to $k$ keep rows with drifts $d\le c\le d+D(k-i)$, each on the common domain $[0,J)$. Each row gives first exits at $b^i$ minus that boundary. These values are below $c+Di\le J$.

Initialize a row at $a$ by descending through the positions $x<b^a$. If $y=T_c(x)$ is below $b^a$, its entry is already known and gives the value for $x$. Otherwise use $y-b^a$. Retain the first $J$ entries. At the next level apply the lower rows with drifts $c,c+1,\ldots,c+D$ in order. This follows by splitting the block into $b$ children, since each exit offset is below the next child width. Equal values after the first child can share the rest of the evaluation.

There are $O(1+Dk)$ rows per level, $b^a\le bJ$, and at most $b$ table lookups per input per level before sharing. At fixed $b$ this takes $O_b(k^2 J)$ elementary operations with the direct table implementation, using $O_b(kJ)$ entries if only consecutive levels are kept. The [bottom-up implementation](verify_exit_ranks.py) also accepts a range of initial drifts. It uses the image of the first child to avoid redundant lookups.

The [second implementation](exit_oracle.py) starts at the requested terminal level and follows each trajectory by subblock exits, memoizing individual queries. It allows the input to start in any child. When a lower exit crosses additional children, integer division by the child width determines exactly how many to skip. It stops the decomposition at single digits, where $T_c(x)=2x+c$. It uses no table from the first implementation.

## 3. Finite result

Use the same parameters throughout the range
$$
 2\le b\le64,\qquad d=256,\qquad k=4\lceil\log_b256\rceil+4.
$$
The two algorithms agreed entry by entry on all **40,832** inputs. For all **210** labels counted across these bases, the computed exit was constant on that label. The check also compared the label at the returned offset with the input label using $Q\equiv1\bmod m$. To reproduce the test, run the following in this directory with Python 3.10 or later.

```text
python -B verify_exit_ranks.py
```

Combining the finite check with Section 1 gives the criterion for every $2\le b\le64$, $0\le e\le255$, and permitted starts up to
$$
 (b M_{255-e}+1)b^{4\lceil\log_b256\rceil+4}.
$$
This statement uses integer computation and a hand proof. It is not a Lean result. Even very large finite values of (1) do not imply that the test succeeds with unbounded $d$. The [local version](CutColors.md) gives another sufficient test by inspecting a short interval at a later position. The [time bound](ExitTimeScale.md) describes how long the initial trajectories can remain separated as $d$ increases.
