# A logarithmic bound in the number of iterated logarithms

Let $T_e(x)=x+s_b(x)+e$ on $x\ge0$, $x+e>0$, with $e\ge0$ an integer. Meeting allows different iteration counts. Let $R_b(e;X)$ count all classes of starts up to $X$, $X\ge1$, and put
$$
                   H_X=1+\log(2+e+\log_b^*X).
$$

**Theorem.** For every sufficiently large $b$, without an exact exit hypothesis,
$$
                         \boxed{R_b(e;X)\ll_b H_X.} \tag{1}
$$
In particular for each fixed drift the growth bound is logarithmic in the number of base-$b$ logarithms needed to reduce the initial cutoff to one. The constant is allowed to depend on the base. No upper bound independent of $X$ follows directly from (1).

This is a hand proof using [FiniteMesh](../comparison/FiniteMesh.md), [TwoUnitTransfer](../comparison/TwoUnitTransfer.md) and [LayerCounts](../comparison/LayerCounts.md). The reason the power in (1) is one is that, on every possible exceptional rotation orbit, the last unresolved comparison can be taken at most **two** units above the first exact unit speed. This assertion concerns which comparison suffices, and does not say the original numerical gaps $C-c_r$ are at most two.

## 1. Restricting the time of a repetition

Write $D=b-1$, $P=b^h$, $Q=P/b$ and use the coefficients of [RaisedCoefficient](RaisedCoefficient.md) on one nonzero label. Let $c_r$ be the first exact unit-speed coefficient for the minimal stable orbit $\mathcal P_r$ of the negative label. Put
$$
          v_r=C-c_r,\qquad k_r=\min(2,v_r),\qquad
          q_r=3+v_r-k_r .
$$
In block 3 of RaisedCoefficient suppose the arrival in block 2 is outside the two accepted end intervals. There is precisely one repetition. Use the orbit $r$ of its normalized phase after the repetition, and denote its input index by $i$. Then
$$
                        q_r Q < i < (3+v_r)Q. \tag{2}
$$
For the right inequality use [FirstUnitCoefficient, Section 5](../comparison/FirstUnitCoefficient.md). In particular $v_r=0$ is excluded by the original lower bound $3Q<i$. Also by [RecordLaunches](../comparison/RecordLaunches.md) the orbit has an early record: otherwise every sufficiently large input of the normalized phase at the translated origin would give an accepted endpoint. This observation only uses the orbit containing that phase. There may be other tags on it with misses.

The left inequality holds already if $v_r\le2$. Otherwise suppose the reset occurs at or before $q_rQ$. Use the current signed depth starting at $q_rQ$, including the reset itself if the indices agree. Its height is below $P$ and at least $-Dh-o_h(h)$ by the signed reverse bound of [PhaseBridgeDelay](PhaseBridgeDelay.md). On subtracting $q_rQ$ from the clock the coefficient becomes $c_r+2$, the time remaining is $E=(b-q_r)Q$, and the local phase stays in $\mathcal P_r$. The positive branch is exact. On negative inputs at local clock $t$ the physical update is
$$
              x'=x+Dh+c_r+2-s(-1-x)-s(t+1),
$$
which is the signed comparison of TwoUnitTransfer with the nonnegative boost $1+s(t)-s(t+1)$, a multiple of $D$. This calculation uses only inputs before the last negative arrival: if that arrival occurs the next offset is already small.

The hypothesis of TwoUnitTransfer is satisfied because the orbit has an early record. There is no further repetition, so that note gives final depth at least $E-o_h(P)$. The next offset is at most $q_rQ+o_h(P)$ and belongs to the left interval since $q_r\le3+\Delta$ and $3+\Delta<M$ in RaisedCoefficient. This contradiction proves (2).

## 2. Counting only the last two possibilities

For the remaining paths use the last uninterrupted nonnegative portion after the reset, which begins at height $O_b(h)$. Remove $q_rQ$ in time. By (2) this gives precisely the comparison at $c_r+k_r$ and ends at clock $dQ=(b-q_r)Q$. A negative-side arrival or a negative end has already been treated by the accepted intervals. The endpoint of the remaining portion lies in
$$
                            [J Q,(d-J)Q],
$$
where $J$ is the simultaneous allowance in LayerCounts. Here we use the entrance intervals of RaisedCoefficient with this allowance, justified by [ExponentialGrid](ExponentialGrid.md). We have $q_r<J$ and $M>3J$. If there had been a previous hit of $dQ$, the decrease to this interval would contradict the reverse bound on $P-1-x$, since the whole portion is below $P$.

Thus the distinct possible exceptional positions are counted by $M_{k_r,h-1}(d)$ of [LayerCounts, Section 3](../comparison/LayerCounts.md). Each such position determines the rest of the physical trajectory. By (8) there, over $H\le h-1\le2H$ the sum of these counts, including all the finitely many orbits of the label, is $O_b(H^2)$. In particular there is a height in that range with $O_b(H)$ possible exceptional positions. Every other path visits one of the bounded number of early points in RaisedCoefficient, (4). The simultaneous final merger of that list is unnecessary for this count.

Use the natural test with drift $a$ within $D$ below $P/3$ and $a\equiv P+Dh-C\bmod D$, and exponent $(P+Dh-C-a)/D$. Its last blocks have exactly the drifts just used. The preceding count gives natural rank $O_b(H)$ along the selected heights. Take $H=O_b(H_X)$ large enough for the transfer of [LayerCounts, Section 4](../comparison/LayerCounts.md), which uses [ExitCertificate](ExitCertificate.md) to cover the original starts at the fixed external drift. The selected heights may depend on the label. Sum the bounds over labels and use the single class of the zero label. This proves (1). $\square$

## 3. A more general interpretation

The same restriction applies at each of the indices in [RecordRuns](RecordRuns.md), with 3 replaced by the block index $j$. If some minimal orbit with $v_r\le1$ occurs in every possible exceptional run, the earlier constant bound on that label applies. Uniform finiteness in the remaining case would follow if a one-unit transfer analogous to TwoUnitTransfer were available on every orbit with an early record. The two-unit proof uses the tracking radius $W_2=b^2+b^{b+3}$ at a mesh order on the scale of $W_2/(100D)$. Simply putting $W_1=b^2$ in that argument does not justify the required recovery after a higher carry. Neither uniform finiteness nor the full meeting criterion is established here.
