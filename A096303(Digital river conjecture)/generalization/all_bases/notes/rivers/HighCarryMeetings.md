# Simultaneous meetings across prescribed large carries

Let $b\ge3$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and $T_e(x)=F(x)+e$.
For a positive integer $B$, write $\nu_b(B)$ for the largest $k$ with $b^k\mid B$.
We treat the $D$ edges of spacing $D$ straddling $B$, namely
$$
 (B-a,\ B+D-a),\qquad 1\le a\le D.
$$
If $\nu_b(B)=k\ge3$ these edges all fall by $(k-2)D$ in one step. The following result makes **all** of them meet, at several prescribed heights at once. No choices of intermediate edges or predictions of colors are used.

## 1. Statement

Fix an integer $N\ge2$ and a nonempty finite set $\mathcal A\subset\mathbb Z^2$ of pairs $(h,j)$. There exist positive integers $p_0,R_0,c_0,n$ and a set of positive integers $q$ of positive lower density with the following property. Put
$$
 Q=b^q,\qquad p=Q+p_0,\qquad P=b^p,\qquad
 k_h=NQ+c_0+h,\qquad d_j=P-DQ-R_0-j .
 \tag{1}
$$
At every sufficiently large such $q$, simultaneously for all $(h,j)\in\mathcal A$, all $1\le a\le D$, and **every** physical boundary
$$
 B=V b^{k_h},\qquad V>0,\qquad b\nmid V,\qquad e+s(V)=d_j,\qquad e\ge0,
 \tag{2}
$$
one has
$$
 T_e^n(B-a)=T_e^n(B+D-a).
 \tag{3}
$$
All positions after the first update through time $n$ stay in $[B,B+b^{k_h})$. Here $n$ is fixed before $q$ tends to infinity. The parameter $c_0$ can be increased as needed in the construction, with the successful set of $q$ and the time bound chosen afterwards.

Two specializations are useful.

* With $(h,0)$ for any fixed finite list of $h$, the **same local drift** works at all those heights. For fixed external $e$, take the same prefix $V$ of digit sum $d_0-e$ and nonzero last digit at all of them. For example use the repunit of that length. These are different physical boundaries.
* With $(h,Dh)$, the quantities $d_{Dh}+Dk_h$ are identical. These are the possible next blocks when the exponent increment is chosen from a fixed finite list and the preceding drift and exponent have been fixed. They are alternatives, and need not all follow the same physical block in a single placement.

Both statements allow one fixed external drift $e$ for arbitrarily large $q$. The local drift in (1) grows with $q$ even in the first specialization. The map on a given physical orbit has no switch of drift.

This is a meeting theorem for the **straddling pairs**. It does not assert that an arbitrary older pair arrives on such an edge. The two first images can be far apart and their intervening points need not belong to the same meeting class.

## 2. Parameters and the first $N+1$ steps

Write $R=R_0+j$, $k=k_h$, $d=d_j$. Choose $R_0$ sufficiently large in terms of $b,N,\mathcal A$, and $p_0$ so that
$$
 Dp_0-R_0=\frac{R_0}{N-1/2}+O_b(1).
 \tag{4}
$$
For example round the desired $p_0$ to the nearest integer. We will choose $c_0$ sufficiently large after this, in particular $c_0+h>p_0+1+\log_b(N+3)$.

At the boundary (2), $s(V-1)=s(V)-1$. Thus after one step the two offsets from $B$ are
$$
 v_1=d+Dk-2a=P+(N-1)DQ+A_1,\qquad
 w_1=d+2D-2a=P-DQ-1-z_1,
$$
where
$$
 A_1=D(c_0+h)-R-2a,\qquad z_1=R-2D+2a-1 .
 \tag{5}
$$
Inside the block the update of an offset is exactly $T_d$. Define integer recursions, as long as their inputs are nonnegative, by
$$
 \begin{aligned}
 A_{i+1}&=F(A_i)-R+s(i)+s((N-i)D),\\
 z_{i+1}&=F(z_i)+R+D-Dp_0-s(i-1)
 \end{aligned}
 \qquad(1\le i\le N).
 \tag{6}
$$
All $A_i$ through $N+1$ are positive if $c_0$ is large, since each update loses at most $R$. For the other recursion, up to its first negative term and including that term,
$$
 z_i=R_0\left(1-\frac{i-1}{N-1/2}\right)
       +O_{b,N,\mathcal A}(\log(2+R_0)).
 \tag{7}
$$
Indeed the initial error is bounded, the constant part of each update has the value given by (4) up to a bounded error, and the at most $N$ nonnegative inputs are $O_{b,N,\mathcal A}(R_0)$ by induction. Their digit sums are $O_{b,N,\mathcal A}(\log(2+R_0))$. Thus $z_i>0$ through $N$ and $z_{N+1}\le-2$. All coefficients in (5) and (6) are independent of $q$.

For large $q$, the actual offsets through clock $N+1$ are
$$
 v_i=iP+(N-i)DQ+A_i,\qquad w_i=iP-DQ-1-z_i .
 \tag{8}
$$
For $1\le i\le N$ the three fields of $v_i$ have disjoint digits, since $A_i<Q$ and $(N-i)D Q+A_i<P$. For $w_i$ use
$$
 s(iP-DQ-1-z_i)=s(i-1)+Dp-D-s(z_i),
$$
by complementing the last $p$ digits, as $0\le z_i<Q$. Substitution gives exactly (6), proving (8). At clock $N+1$ both offsets consequently have the form
$$
 (N+1)P-DQ+u,\qquad u>0
 \tag{9}
$$
with $u=A_{N+1}$ or $u=-1-z_{N+1}$. Their difference is a multiple of $D$, since the first difference was a multiple of $D$ and $F(x)\equiv2x\bmod D$.

## 3. A variable coordinate exposed one step later

For (9), with $u<Q$ and $i=N+1$, use
$$
 s(iP-DQ+u)=s(i-1)+D(p-q)-(D-1)+s(u).
$$
Indeed $s(b^{p-q}-D)=D(p-q)-s(D-1)$. Thus the offset at $i_0=N+2$ is $i_0P-DQ-1-Z_{i_0}$, where
$$
 Z_{i_0}=Dq+R+D-2-Dp_0-s(N)-F(u).
 \tag{10}
$$
At every further fixed number of steps the offset is $iP-DQ-1-Z_i$ with
$$
 Z_{i+1}=F(Z_i)+R+D-Dp_0-s(i-1).
 \tag{11}
$$
This uses the complement identity of Section 2 again. For any fixed horizon all these $Z_i$ are $Dq+O(\log(2+q))$, with the implied constant allowed to depend on the horizon and the fixed parameters. They are therefore nonnegative and below $Q$ for large $q$.

Every formula is legitimate inside the physical block. In fact all the offsets for any fixed horizon are positive and at most $(n+1)P$ eventually. Since $N\ge2$, the ratio $b^{k_h}/P$ tends to infinity.

## 4. Meeting finitely many pairs at once

For each pair take its two $Z$ coordinates. Their initial difference is fixed and divisible by $D$. Within a pair the time-dependent additive terms of (11) agree. Over any fixed finite horizon, after writing $q=q_*+U$, the full array has the form
$$
 Z_{a,t}=C_{a,t}+DU+\sum_{l<t}s(Z_{a,l})
$$
with $t=1$ corresponding to $i_0$. The intercepts are nonnegative for sufficiently large fixed $q_*$. The general array result in [JointDigits, Section 1](JointDigits.md) applies. In particular a finite future word of residues on one row can be prescribed with positive limiting probability after conditions on all earlier columns of all rows, whenever those conditions have probability bounded away from zero.

Here are details of the finite prescription. Treat the pairs one at a time. Suppose the event already specified through column $t-1$ has probability at least $\theta>0$ for all sufficiently long intervals of $U$ beginning at zero. All earlier pairs have already met by column $t$. For the new pair, let the two initial values differ by at most $W$. Choose $l$ so large that
$$
 2(t-1)(W+tDl+1)b^{-l}<\theta/2 .
$$
Require its first row in columns $1,\ldots,t-1$ to stay more than $W+tDl$ from the ends of its $b^l$-block. Enlarge $l$ to make the inequality strict with room to spare. The uniform individual marginals and a union bound lose at most $\theta/2$ for long enough intervals. At each of these steps the two coordinates stay in the same digit block, so their distance increases by at most $Dl$. Their distance at column $t$ is at most $W+tDl$ and is still a multiple of $D$.

Starting at column $t$, the finite word in [EdgeChoices, Section 2](EdgeChoices.md) folds the entire progression within this radius around the first row to one point. Indeed every update uses the same translation on both members of the pair, and the relative images in a common digit block are independent of that translation. Apply [JointDigits, equation (1)](JointDigits.md) to append this word. This retains a fixed positive lower probability and makes the pair equal by a fixed later column. For the first pair start with $t=1$ and no prior constraints. The number of pairs is fixed. This gives a finite common horizon and positive lower density in $q$.

## 5. Scope of the constants

The finite list $\mathcal A$, the multiplier $N$, and all the constants in (4)–(11) are fixed **before** taking $q$ large. There is no estimate here for a list growing with $q$, or for arbitrarily many successive greedy tests whose value of $d+Dk$ changes by one each time. Only a fixed final family of alternatives can be imposed directly by this result. The height multiplier $N$ can be chosen as large as desired in advance. In particular it can exceed the constant in a prior $O(\log P)$ bound for the total increase of exponents, since $\log_b P=Q+p_0$.

## 6. Neighborhoods and consecutive physical blocks

One can replace (3) by the following stronger conclusion for any **fixed** integer radius $W\ge D$, allowing the constants to depend on $W$. Write $m$ for the odd part of $D$. For every integer $u,v\in[-W,W]$ one has
$$
 T_e^n(B+u)=T_e^n(B+v)\quad\Longleftrightarrow\quad
 u\equiv v\pmod m. \tag{12}
$$
Indeed the first offset for $-a<0$ is $d+Dk-1-a-s(a-1)$, and the first offset for $v\ge0$ is $d+F(v)$. Thus replace $2a$ by $1+a+s(a-1)$ in the definition of $A_1$ and use $z_1=R-F(v)-1$ on the other side. These are bounded changes in the constants. Taking $R_0$ and then $c_0$ sufficiently large gives exactly (7)–(11) for the whole neighborhood. At clock $N+2$ each group at fixed $(h,j)$ has bounded diameter. The differences are divisible by $m$ precisely for initial differences divisible by $m$, by doubling and the fact that the reflection in (10) changes signs only.

For the simultaneous argument, treat all pairs with initial differences divisible by $m$, using the same avoidance conditions as in Section 4. Before folding a pair in a bounded radius, use $\alpha=\nu_2(D)$ preliminary letters keeping the two coordinates in a common digit block at each step. Their difference then becomes divisible by $D$ by doubling. Explicitly choose a block size $b^l$ with $b^l>2(W'+\alpha Dl+1)$ for a bound $W'$ at the beginning of these letters, and place the first coordinate near the middle at every step. The difference grows by at most $Dl$ at each step. Fold the resulting bounded progression as before. This is also the finite-word argument of [IndividualWords, Section 5](IndividualWords.md). The reverse implication of (12) follows from doubling modulo $m$.

There is an actual consecutive placement for every fixed length $t$ and menu length $L$. In (1) include
$$
 (h_i,Dh_i-i),\qquad h_i=\sum_{j=1}^i\tau_j,\qquad
 0\le i\le t,\quad 1\le\tau_j\le L,
$$
for **all** such lists, with $h_0=0$. After a successful $q$ is chosen, fix any one list and any fixed external $e$. Write $k_i'=k_{h_i}$ and $d_i'=d_{Dh_i-i}$. Then $d_i'+Dk_i'=d_0'+Dk_0'+i$. Use a final repunit prefix $V_t$ of length $d_t'-e$, positive for large $q$, and put $V_{i-1}=V_i b^{\tau_i}-1$. The identities
$$
 Y_i=V_i b^{k_i'},\qquad
 Y_{i-1}+b^{k_{i-1}'}=Y_i,\qquad
 e+s(V_i)=d_i',\qquad b\nmid V_i
$$
give consecutive physical blocks with precisely the required drifts. Every one of these junctions satisfies (12) before leaving its block. The same parameter $q$ supports every alternative list, with the physical placement allowed to depend on the list.

The width $W$, the number $t$ of tests, and the number $L$ of alternatives are fixed here. For older inputs the possible entrance offsets are generally of order $P$, so this neighborhood statement does not cover them all.

## 7. One local drift for several height multipliers and separated neighborhoods

In fact the same local drift can serve several multipliers at once, and the starts can include entire neighborhoods at distances of order $p$. Fix $N_*\ge2$, $W\ge D$ and the finite list $\mathcal A$. Choose $R_0,p_0$ by (4) with $N=N_*$ and keep $Q,p,P,d_j$ as in (1). Use **all** heights
$$
 k=Np+h,\qquad 2\le N\le N_*,\quad (h,j)\in\mathcal A .
$$
Then one common time $n$ and a set of $q$ of positive lower density give, at every boundary (2) with the indicated $k,d_j$,
$$
 \begin{gathered}
 \mathcal W_N=\bigcup_{\ell=-N}^{N_*}
     \bigl(\ell Dp+[-W,W]\bigr)\cap\mathbb Z,\\
 T_e^n(B+u)=T_e^n(B+v)
 \quad\Longleftrightarrow\quad u\equiv v\pmod m
 \qquad (u,v\in\mathcal W_N).
 \tag{13}
 \end{gathered}
$$
The intersections with the integers in this notation refer to every interval in the union. All these positions have entered the block after one update. The same $V$ and the same $d_0$ serve every $N,h$ when all $j=0$. Their heights now differ by as much as $(N_*-2)p+O(1)$. This is a family of separated neighborhoods. The spaces between them are not covered by (13).

Here is the proof. Put $\delta=Dp_0-R_0=R_0/(N_*-1/2)+O_b(1)$, and as before $R=R_0+j$. Label an initial offset $u$ by its effective index $l$ as follows.
* If $u\ge0$ and $u=\ell Dp+v$ with $|v|\le W$, use $l=\ell$.
* If $u<0$ in that interval, use $l=N+\ell$.

For large $q$, $0\le l\le N_*$. By the first-offset formulas of Section 6, the offset at clock one is
$$
 P+(l-1)DQ+lDp_0-R+O(\log(2+R_0)).
 \tag{14}
$$
The error here and below can depend on $b,N_*,W,\mathcal A$. It is **independent of $q$** once $q$ is large. For example, if $\ell>0$ then $s(u)=s(\ell D)+s(\ell Dp_0+v)$ since the latter argument is positive and below $Q$. If $\ell<0$, apply the same decomposition to $-u-1$; if $\ell=0$ the digit cost is bounded directly. This proves (14), including the contribution $Dh$ for a negative initial offset.

If $l>0$, use the first recursion of (6) with $N$ there replaced by $l$. At clocks $1\le i\le l+1$ this gives
$$
 iP+(l-i)DQ+A_i,\qquad
 A_i=lDp_0-iR+O(\log(2+R_0)).
$$
All inputs $A_i$ through $l$ are positive, since $A_l=l\delta+O(\log(2+R_0))$. For $l<N_*$, the next offset takes the form
$$
 (l+1)P-DQ-1-z_{l+1},\qquad
 z_{l+1}=R_0-l\delta+O(\log(2+R_0)).
$$
This is positive in its $z$ coordinate, and the formula covers $l=0$ directly by (14). Apply the second recursion of (6) from clock $l+1$. Uniformly through clock $N_*+1$ it gives
$$
 z_i=R_0-(i-1)\delta+O(\log(2+R_0)).
$$
Thus the input stays positive through $N_*$ and the last $z_{N_*+1}$ is at most $-2$. If $l=N_*$ instead, the last $A_{N_*+1}=N_*\delta-R_0+O(\log(2+R_0))$ is already positive. These estimates follow by the same fixed-length induction as (7). The strict margins at both signs are positive multiples of $R_0$ for sufficiently large $R_0$.

Consequently every trajectory in (13), for every height, has offset $(N_*+1)P-DQ+u'$ with a fixed positive integer $u'$ at clock $N_*+1$. Equations (10)–(11) now apply with $N_*$ in place of $N$. Use the simultaneous prescription in Section 6 for all these finitely many rows. This proves (13), with room in each block since every multiplier is at least two. $\square$

For an immediate consequence at one fixed boundary, an entire neighborhood of a positive multiple $\ell Dp$ and the corresponding neighborhood of zero are pairwise identified at the common time when their offsets agree modulo $m$. Thus the forced meeting includes gaps increasing like $\log_b d_j$. It does not apply to a pair whose gap has an arbitrary remainder modulo $Dp$.

The [arithmetic checks](verify_active_carries.py) use sparse signed sums of powers to test the physical updates without expanding the enormous numbers. They check finite identities, not the eventual density or any universal coalescence assertion.

## 8. An infinite family of exponents with one choice of the low parameters

Fix a positive integer $S$. In Section 7 one can use
$$
 Q=A b^q,\qquad A\ge1,\qquad b\nmid A,\qquad s(A)\le S,
 \tag{15}
$$
**simultaneously for every such $A$**. Choose $R_0$ sufficiently large also in terms of $S$. There is a common horizon and a common set of successful $q$ with bounded gaps beyond a fixed threshold. Only $Q,p,P,k,d_j$ need to be updated according to (15). In particular with $S=2$, a single sufficiently large successful $q$ gives
$$
 p=b^t+b^q+p_0\qquad\text{for every }t>q.
$$
This family permits arbitrary gaps between the two displayed nonzero digits.

To prove the claim, use $s(xy)\le s(x)s(y)$ by expanding one factor in digits and applying subadditivity. For every bounded nonnegative integer $c$, $s(cDA)$ is uniformly bounded. Also $s(DA-1)=s(DA)-1$ since $b\nmid DA$. In Section 7 the initial decompositions and positive recursions now use $s(cDA)$ instead of $s(cD)$ for the coefficient of $Q$. The negative inputs satisfy
$$
 s(iP-DQ-1-z)=s(i-1)+Dp-s(DA)-s(z),\qquad 0\le z<b^q .
$$
For the clock with a positive remainder,
$$
 s(iP-DQ+u)=s(i-1)+D(p-q)-s(DA-1)+s(u),\qquad 0<u<b^q .
$$
Indeed $DA<b^{p-q}$ for all these $A$ when $q$ is large, uniformly since $p=A b^q+p_0$. The error estimates and sign margins of Section 7 are unchanged: the finitely many digit costs just discussed are bounded independently of $A,q$. In these decompositions all low remainders are below $b^q$ for sufficiently large $q$, uniformly for every fixed horizon.

The new analogue of (10) is
$$
 Z_{N_*+2}
   =Dq+R-1-Dp_0-s(N_*)+s(DA-1)-F(u').
$$
In (11) replace the additive $D$ by $s(DA)$, retaining $Dp_0$ as written. Only finitely many arrays of intercepts and updates can occur, because all the dependence on $A$ is through the finitely many bounded integers $s(cDA)$ and $s(DA-1)$. Apply Section 4 to the combined finite list of arrays. This works for the infinite set (15) at once.

For the bounded gaps assertion, the test in Section 4 is uniform over all sufficiently large lower endpoints $q_*$ of the interval sampled. In fact its prefix avoidance and appended words depend on the finitely many initial **differences** and on the number of rows, independently of a common addition $Dq_*$ to their intercepts. JointDigits gives uniform errors in those intercepts. Thus one sufficiently large fixed interval length works starting at every sufficiently large $q_*$. The same argument strengthens the density statement of Section 1 to bounded gaps as well.

No uniformity in unbounded digit weight $S$, window width $W$, number of alternatives or multiplier bound $N_*$ is asserted. Physical boundaries in (2) change as $A$ changes, even when the external drift stays fixed.
