# Uniform finiteness of the meeting classes in sufficiently large bases

Let $b\ge2$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and $T_e(x)=F(x)+e$ for an integer $e\ge0$. Consider all integer starts $x\ge0$ with $x+e>0$. Two starts belong to the same class if some iterate of one equals some iterate of the other. The iteration counts may differ.

**Theorem (hand proof).** For every sufficiently large base there is a finite number $K_b$ such that
$$
              \boxed{\quad\sup_{e\ge0}\#\{\text{meeting classes of }T_e\}
                               \le K_b .\quad} \tag{1}
$$
There is no hypothesis on early exact exits at the upper thresholds. The bound applies to all starts, with no size cutoff. It does not identify the number of classes with the number of doubling cycles.

The proof combines [ImageLoss](../comparison/ImageLoss.md) with a uniform control of the records that it counts after one transfer. The control uses the speed-$b$ upper estimate of [SpeedBCeiling](../comparison/SpeedBCeiling.md) and the table of [SpeedBRecords](../comparison/SpeedBRecords.md). The latter table is at the auxiliary coefficient $b+c$. The coefficient in the original signed transfer is only $c+2$.

## 1. The single displaced input interval

Use the notation of [BoostedShift](../comparison/BoostedShift.md) on a full stable nonzero cycle $\mathcal P$. Write
$$
 a_0\le c\le C-2,\qquad a=c+2,\qquad A=b+c,\qquad
 B=b^n,\qquad R=B/b .
$$
At order $n+1$ use the signed transfer
$$
 z'=\begin{cases}
       F(z)+a-s(t),&z\ge0,\\
       z+D(n+1)-1-s(-1-z)+a-s(t),&z<0 ,
     \end{cases}
 \qquad z-t+a-1\equiv 2^t p\pmod D,\qquad p\in\mathcal P . \tag{2}
$$

**Lemma.** For a fixed $\epsilon_b>0$ and all sufficiently large $n$, every input at time zero satisfying $|z(0)+B|\le\epsilon_b B$ has a first hit of zero from below by clock $R$. Its lead and overshoot are exactly the speed-$b$ record for tag $2^R p$ at $A$. Consequently there is at most one subsequent record at clock $bB$ or its first hit, per initial phase, on the continuations that are defined.

**Proof.** Take the smaller of the two positive allowances of BoostedShift and SpeedBRecords, and reduce it further below $1/2$. Set $y=z+B$. Until $y=B$ is attained it has the signed equation (3) of BoostedShift, with coefficient $A$, signed order $n$ and phase $y-t+A-1\equiv2^t p$. Use the cuts $I_j=jR/b$, $Y_j=bI_j$ of SpeedBRecords with $S=R$ and $h=n-1$. Its upper estimates apply to every nonnegative portion of $y$. The first height has the required allowance and any fresh entry has height $O_b(n)$. In particular $B$ cannot be attained before the last coarse cell, and the upper excess at each preceding $I_j$ is $O_b(n)$.

Put $I=I_{b-2}$ and $J_1=I_{b-1}$. The lower argument of BoostedShift, (6), gives
$$
                     y(I)\ge bI-C_3 n .
$$
The state has remained in the signed chart up to this point. At $I+i$, for any bounded nonnegative $i$ and while below $bI$, the deficit $v=bI-1-y$ satisfies
$$
                        v'=F(v)+1-D(n-1)-A+s(i). \tag{3}
$$
Indeed the order of $bI$ is $n-1$. Thus it returns to a nonnegative excess within a bounded number of clocks. Take a fixed power $U$ of $b$ exceeding $2C_3/D+5$. A fresh fall before $I+U$ has deficit $O_b(1)$ by the bounded clock cost, so (3) gives a clock $t_0=I+U+i$, $0\le i\le2$, with $y(t_0)\ge bI$. For all these assertions the constants are fixed before $n$ tends to infinity.

On the shifted clock $t-U$ the lower comparison has coefficient $A-1\ge\lceil b/2\rceil+8$ by subadditivity. At $t_0$ it is above $b(t_0-U)-2b$. Use the barrier of [SpeedB, Section 2](../comparison/SpeedB.md) as in BoostedShift, Section 1, up to $J_1$. In particular it stays positive. We claim that at $J_1$ it is either above or at $Y_{b-1}$, or has a deficit at most $D(n-2)+o_n(n)$ below it.

If there was a hit of $Y_{b-1}$ by this time, use (4) of SpeedBRecords. Otherwise the ordinary barrier at $J_1$ gives a bounded deficit, unless we are inside one of its recovery intervals. On such an interval a watched level $V$ of order $k$ has been attained, and the state is at least $V-1-3Dk$. The interval ends by shifted clock $V/b+6$. Consequently
$$
                   b(J_1-U)-6b\le V< bJ_1 .
$$
All levels in this fixed-width range have bounded order for large $n$, since $bJ_1$ is divisible by $b^{n-1}$ and the upper endpoint is excluded. Thus this case also gives a bounded deficit. This verifies the claim.

At $J_1$ the recovery of SpeedBRecords, Section 2, gives a nonnegative excess of size $O_b(n)$ at local clock zero, one or two. From then to the hit of $B$ the local comparison is exact at $A$. The initial height fits $(n-2)^{12}$. By part 2 of that theorem it reaches the target with the unique positive-lead record for the deadline tag. Subtracting $J_1,bJ_1$ preserves that tag and the first hit was not earlier. In the original coordinates of (2) the hit is $z=w$ at $R-\tau$. It determines the continuation uniquely, even if the state subsequently falls below zero again. This proves the lemma. $\square$

## 2. A bounded mean for all intermediate endpoints

Fix a minimal rotation orbit $\mathcal P_r$ of size $u$ with first exact unit-speed coefficient $c=c_r$ and gap $C-c\ge2$. Use the partial functions $G_n$ at $c+2$ in ImageLoss. Let
$$
             \rho_n=|\operatorname{im}G_n|,\qquad
             Z_n=\rho_n-|\operatorname{im}G_n^2| .
$$
Apply Section 1 of ImageLoss at $\epsilon=\epsilon_b/2$. With $E_n$ as there one has $\sum_{n\le H}E_n=O_b(H)$.

In the count of $\rho_{n+1}$ the witnesses at mesh $B$ high at cuts two, three and four cost at most $|\operatorname{im}G_n^2|$. From the other witnesses, except for $O_b(E_n)$ records, the inputs to the next transfer satisfy (2) with $|z(0)+B|\le\epsilon_b B$. Their phase is in $\mathcal P_r$, so the lemma allows at most $u$ images. This replaces (5) of ImageLoss by
$$
                 \rho_{n+1}\le \rho_n-Z_n+u+O_b(E_n) . \tag{4}
$$
It follows by summing and dropping the final negative rank that $\sum_{n\le H}Z_n=O_b(H)$. Thus the bound for the intermediate terminal positions at $c+2$ in Section 3 of ImageLoss becomes
$$
                    \sum_{n\le H} M_{2,n}(d)=O_b(H),
                    \qquad b-2J_*\le d\le b . \tag{5}
$$
The corresponding estimate at $c+1$ was already proved in [LayerCounts, (8)](../comparison/LayerCounts.md). All statements concern the mean over the integer exponents at each fixed base.

## 3. Passing to all starts

We recall the link to the ordinary river to specify the quantifiers. Write $D=2^\alpha m$, $m$ odd. Fix a nonzero doubling cycle of $x+e\bmod m$ and take the stable negative lift. By [LogStarBound, Sections 1–2](LogStarBound.md), the test in block three requires only the coefficients $c_r+k_r$ on the minimal rotation orbits, with $k_r=\min(2,C-c_r)$. A gap zero cannot give an exceptional entrance. The reduction uses [TwoUnitTransfer](../comparison/TwoUnitTransfer.md) on the orbits with an early tag and [RecordLaunches](../comparison/RecordLaunches.md) to exclude the other orbits. It does not bound the original gaps by two.

At height $h=n+1$ every exceptional position in this test is counted by one of the $M_{k_r,n}(d)$ with $d=b-3-(C-c_r)+k_r$. For sufficiently large $b$ these lie in the range of (5). Every remaining path visits one of a fixed finite list of early points. Summing over the orbits and using (5) and the $k=1$ estimate gives arbitrarily large heights with a number of possible positions bounded by a constant depending on the base. The estimate is uniform over any allowed choices of the next drift, since only the preceding blocks enter the count.

For each such height choose the natural test of LayerCounts, Section 4, with drift within $D$ below $b^h/3$ and the prescribed residue. It has bounded first-exit rank on this label. Its drift tends to infinity. By [ExitCertificate, Section 1](ExitCertificate.md) these ranks bound the number of classes on the label from any fixed finite set of starts at any fixed external drift $e$, on taking a sufficiently high test. A larger collection of classes would already have a finite set of representatives violating that bound. Finally there are only finitely many labels at this base, and the zero label is one class. This proves (1). $\square$

**Scope.** The argument gives a finite constant for each sufficiently large base. It gives neither a small explicit base cutoff nor a proof that two starts with the same doubling label always meet. The [integer checks](../comparison/verify_speed_b_records.py) test the shift, the two different signed orders, and the table identities. The conclusions for unbounded exponents are hand arguments.
