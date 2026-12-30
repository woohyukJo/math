# Reverse estimates at every positive integer stride

Fix $b\ge2$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and $G(v)=\max_{0\le x\le v}F(x)$. Let $q\ge1$ be any fixed integer. For every integer $a$ and $H\ge1$ let $R_a(H)$ be the maximum, or supremum, of all states in
$$
 X'=\max\{H,G(X)+a-s(t)\},\qquad X_{\rm start}=H, \tag{1}
$$
where $t$ runs through any finite decreasing arithmetic progression of nonnegative integers with step $-q$. In particular the residue of the last clock is arbitrary.

**Theorem.** For each fixed $a$ and each $0<\gamma<\sqrt{2/D}$,
$$
 R_a(H)=H+O_{b,q,a,\gamma}\!\left(H b^{-\gamma\sqrt{\log_b H}}\right).
 \tag{2}
$$
For growing positive coefficients,
$$
 \log_b R_a(1)\le \frac{a^2}{2D}+O_{b,q}(a\log(2+a)). \tag{3}
$$
For $q\mid b$, (2) sharpens the bound in [FiniteExit](../common/FiniteExit.md) for its reverse words. The extension to other strides is useful in [RowSpeed](RowSpeed.md).

There are three stages to the proof. We first establish a weaker reverse bound. That bound gives a uniform lower estimate on an increasing clock with a large fixed coefficient. Complementing the state converts the lower estimate into a more efficient induction for (1).

The [Lean proof for stride one](../../lean/Classification/General/Reverse.lean) establishes finiteness directly for segments with arbitrary lower endpoints. [The pivot argument](../../lean/Classification/General/ReversePivot.lean) gives the relative bound $R_a(H)<H+\lfloor H/k\rfloor$ for every fixed positive integer $k$ and sufficiently large $H$. This is the precision needed for the signed chart. The explicit rate in (2) and the other strides are outside that formal statement.

## 1. A preliminary estimate

For depth $j$ use the entire decreasing list of one residue modulo $q$ in $[0,b^j)$. Any word in (1) is a segment of one such list. Since the update is nondecreasing in $X$ and the floor is $H$, it suffices to bound these whole lists. Dividing a list of depth $j+1$ into intervals $[d b^j,(d+1)b^j)$ gives lists of depth $j$ with possibly different residues. On each of them the coefficient becomes $a-d$.

Suppose $R_{a-1}(H)<b^\ell$, and let $A\ge\max(a,0)$. For the first $b^\ell$ steps of a whole list of depth $j$ the clock is $b^j-1-u$ with $0\le u<q b^\ell$. Thus its cost is at least $Dj-D\ell-O_{b,q}(1)$. Choose an integer $n$ with
$$
 n=2\ell+\lceil A/D\rceil+C_{b,q}
$$
where the constant is sufficiently large. At each depth $j\ge n$ the preceding steps exist and each decreases an input below $b^\ell$ by at least one until the floor is reached. Here we use $G(x)\le x+D\ell$ there. With starting value $b^\ell-1$ this gives agreement with the list started at $H$ within $b^\ell$ steps, by monotonicity.

For depths up to $n$ the peak is less than $b^{2n}$ by first crossing, since $H+(2Dn+A)b^n<b^{2n}$ after increasing the constant. For depth $j+1$ with $j\ge n$, every nonfinal list of depth $j$ preserves the strict bound $b^\ell$ by the initial descent and then the bound at coefficient $a-1$. On the last list use the initial descent, then the depth-$j$ bound at coefficient $a$ starting at $H$. Thus $R_a(H)<b^{2n}$.

Put $l=\lceil\log_b(H+1)\rceil$. The floor is invariant at coefficient $-Dl$. Applying the preceding induction up to any fixed coefficient gives
$$
 \log_b(R_a(H)+1)\le (1+l)^{O_b(1)} b^{O_b(l)}\,C_{b,q,a} .
$$
In particular all peaks are finite. To improve this bound use any positive pivot $P$. Subadditivity gives
$$
 R_a(H)\le P+R_{a+s(P)}\big(\max(1,H-P,G(P-1)+a-P)\big). \tag{4}
$$
Indeed every crossing into the excess over $P$ fits the indicated floor and subsequent excesses satisfy the comparison on the same clock. Use the pivot $b^l$ and then the same rule on the resulting floor. The two new floors are $O_{b,a}(1+l)$ and $O_{b,a}(1+\log(1+l))$, since $G(b^l-1)=b^l-1+Dl$. The crude estimate on the second floor gives an exponent polynomial in $\log(2+l)$, which is $o(l)$. Therefore $R_a(H)=O_{b,q,a}(H)$.

For fixed $r$ round $H$ up to a multiple of $b^{l-r}$ for $l>r$. This costs at most $b^{1-r}H$ and the pivot has digit sum at most $D(r+1)$. Its crossing floor in (4) is $O(l)$ since $P\le b^l$. The linear bound at a fixed coefficient and then $r\to\infty$ give
$$
 R_a(H)=H+o_{b,q,a}(H). \tag{5}
$$

## 2. Recovery on the increasing clock

**Lemma.** For some constant $A_0=A_0(b,q)$ the following holds at every $a\ge A_0$. Start with $y\ge0$ at clock $t=r$, $0\le r<q$, and take steps
$$
 y'\ge F(y)+a-s(t),\qquad t'=t+q .
$$
All outputs are nonnegative and $y\ge t-O_{b,q}(1+\log_b(2+t))$. In particular the state reaches $b^\ell$ within a clock interval $[0,b^{\ell+C}]$ for a fixed $C=C(b,q)$.

**Proof.** The first step gives $y'\ge t'$ by a sufficiently large $A_0$. Call $y\ge t$ a checkpoint. We show that any loss of a checkpoint is repaired near the next carry. Take $a\ge A_0$ large compared with $q$. If $y=t$, the next step is a checkpoint. For $y>t$ let $k$ be the highest differing digit position of $y,t$ and $B$ the next multiple of $b^k$ after $t$. Write
$$
 t=B-u,\qquad y=B+z,\qquad 1\le u\le b^k,\quad z\ge0,\quad K=Dk .
$$
The common higher digits give $\nu_b(B)=k$, $s(y)=s(B)+s(z)$ and $s(t)=s(B)-1+K-s(u-1)$. For $v=B-1-y$ we get
$$
 v'\le K-a-2-F(z)-s(u-1). \tag{6}
$$
A loss requires $v'\ge u-q$. Consequently $u\le K+q$, and the lower bound $K\ge a+3-q$ allows us to impose a fixed lower threshold on $k$ by the choice of $A_0$. We may require $K+3q<b^k/2$ and $R_0(K)\le 5K/4<b^k/2$ by (5).

If the first output is still at least $B$, a loss is possible only if the new clock exceeds $B$. The state is then within $q$ of $B$ and the following step restores a checkpoint by $a\ge A_0$. Otherwise, while below $B$ and before its clock the displacement $v\ge0$ obeys
$$
 v'\le F(v)-a-s(u-1).
$$
The decreasing costs have stride $q$ and argument $u-1$. By (6) and (5), $v\le5K/4$ until the first clock at least $B$, including its input if still below $B$. This validates the complementary digits and keeps all states positive. An earlier return to $B$ is a checkpoint.

At clock $B+j$, with $0\le j<3q$, a remaining input below $B$ satisfies
$$
 v'\le F(v)-K+1-a+s(j).
$$
The first such step, taken with $j<q$, gives $v'\le K/3$ for large $k$. A second one from below $B$ gives $v'\le-K/2$, a checkpoint. If instead an output reaches $B$ but lags behind its clock, the next step restores the checkpoint since $s(y)\ge s(B)$ in that short interval and $a$ dominates $3q+\max_{j<3q}s(j)$. This also covers a return on the step crossing the clock $B$. The constants do not depend on $a\ge A_0$.

Every lag in this argument is $O(K+q)$, with $t\ge B-K-q\ge b^k/2$ at its start. This proves the stated lower bound. The assertion on reaching a power follows by taking the horizon a fixed factor larger than the power and enlarging it for bounded $\ell$. $\square$

## 3. The improved coefficient induction

Suppose $R_{a-1}(H)<b^\ell$. As in Section 1 take a list of depth $j$ with input $X=b^\ell-1$ at its start. Until the floor $H$ is reached put $y=b^\ell-1-X$. The upper envelope $G(X)$ in (1) can choose an integer $x\le X$ with $F(x)=G(X)$. Put $w=b^\ell-1-x\ge y$. While the output is above the floor and the preceding input is below $b^\ell$, complementation gives
$$
 y'=F(w)+D(j-\ell)-a-s(u),\qquad u=b^j-1-t .
 \tag{7}
$$
Here $u$ starts in $[0,q)$ and increases by $q$.

The lemma of Section 2 applies even with the additional choice of $w\ge y$ before each update: the sequence of chosen $w$ satisfies its lower inequality, and a last output can be appended unchanged. This is why no monotonicity of $F$ is required. Take
$$
 n=\ell+\lceil\max(a,0)/D\rceil+C_1 ,
$$
with $C_1$ sufficiently large in terms of $b,q$. For $j\ge n$ the coefficient in (7) is at least $A_0$ and there are enough clocks for the crossing statement. Nonnegativity in the lemma prevents $X$ from reaching $b^\ell$ before agreement. If the floor were never reached we would obtain $y\ge b^\ell$ or $w\ge b^\ell$, both impossible. Agreement therefore holds on every whole list of depth at least $n$.

For depths at most $n$ use the strict bound $b^p$ where
$$
 p=n+\lceil\log_b(2+n)\rceil+C_2 .
$$
Indeed $H+(Dp+\max(a,0))b^n<b^p$ for a sufficiently large $C_2=C_2(b,q)$, since $H<b^\ell$ and $\max(a,0)\le Dn$. The depth induction of Section 1 now gives $R_a(H)<b^p$. Thus one coefficient increase requires an exponent increment at most
$$
 \frac{\max(a,0)}D+O_{b,q}\big(1+\log(2+\ell+\max(a,0))\big). \tag{8}
$$

For $H=1$ start at coefficient $-D$ and sum (8). The exponents up to coefficient $a\ge1$ are $O_{b,q}((a+1)^2)$ by induction, so the logarithmic terms sum to $O_{b,q}(a\log(2+a))$. This gives (3).

More generally, put $a_+=\max(a,0)$ and take $H\ge2$. Section 1 of [RowSpeed](RowSpeed.md) gives $Y=O_b(H)$ with $Y\ge H$ and $G(Y)-Y=J_0(H)=\log_b^* H+O_b(1)$. Thus a start at floor $H$ stays at most at $Y$ for coefficients at most $-J_0(H)$. Starting at exponent $\lceil\log_b(Y+1)\rceil$ yields
$$
 \log_b R_a(H)
 \le \log_b H+\frac{a_+^2}{2D}
 +O_{b,q}\!\left((1+a_++\log_b^* H)
       \log(2+a_++\log_b H)\right). \tag{9}
$$
For the summation, throughout (8) one may first use the rough polynomial bound $O_{b,q}((1+a_++\log_b H)^2)$ on the exponents. This follows by induction from (8), or by bounding each logarithm by a constant times the square root of its argument and inducting on the square root of the exponent.

## 4. A closer pivot

Take $l=\lceil\log_b(H+1)\rceil$ and $r=\lfloor\gamma\sqrt l\rfloor$. Round $H$ up to a multiple $P$ of $b^{l-r}$ and apply (4). We have $s(P)\le D(r+1)$, $P-H\le b^{l-r}$ and the new floor is $O_b(l+|a|+1)$. For fixed $a$ the new peak has base-$b$ logarithm at most
$$
 \frac{D r^2}{2}+O_{b,q,a}(r\log(2+l)+\log^2(2+l))
$$
by (9). Since $D\gamma^2/2<1$, this is less than $l-r$ for sufficiently large $l$. The rounding error and the new peak together give (2). $\square$

The only input from RowSpeed is its sparse ceiling (2), which follows directly from [SparseBoundary](../rivers/SparseBoundary.md). The use of the reverse estimate in the physical application of RowSpeed creates no circular dependence.
