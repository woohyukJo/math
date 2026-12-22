# Signed rows and the reverse estimate

The [Lean reduction to four blocks](LeanBlocks.md) leaves a local problem in each block. Here we prove the common passage bounds, including the negative branch and its recovery. The implementation uses the existing library for $6\le b\le16$. The radix-specific restrictions on arrival intervals remain separate.

## 1. Time and phase

Put $D=b-1$, $P=b^h$, $H=Dh$, $B=P^2$, $0\le a\le2D$ and $d=P-H-a$. Assume $h$ sufficiently large. Starting from $0\le u\le P+H$, write the physical position as
$$
 Z=(i+1)P-1-w,\qquad -P\le w<P .
$$
Initially $i=r=0$, $w=P-1-u$. Write $s=s_b$ and $F(x)=x+s(x)$. Set
$$
 W=\begin{cases}
 F(w)+a-s(i)&w\ge0,\\
 w+H+a-s(-1-w)-s(i+1)&w<0.
 \end{cases}
$$
For $W<P$ advance to $(i+1,r,W)$. Otherwise use $(i,r+1,W-P)$. Indeed in the positive branch the suffix of $Z$ is $P-1-w$, of digit sum $H-s(w)$. In the other branch it is $-1-w$ with prefix $i+1$. Both rules give $T_d(Z)=(i+2)P-1-W$. Subtracting $P$ from $W$ and retaining $i$ gives the same number. Inductively
$$
 Z=T_d^{i+r}(u),\qquad
 w-i+a-1\equiv-2^{i+r}(u+d)\pmod D .
$$
This identity uses no modular inverse of 2. See [Clock](../../../classification/lean/Classification/Clock.lean) and [Run](../../../classification/lean/Classification/Run.lean).

## 2. Reverse bounds

For integers $C$ and $X\ge0$, say that $V$ bounds the reverse comparison if for every $c\le C$ there is a function $f$ on the nonnegative integers with
$$
 X\le f(j)\le V,\qquad
 F(y)+c\le f(j)+s(j)\quad(0\le y\le f(j+1)).
$$
This is the unaligned version of [Rev](../../../zero_cycle/lean/ZeroCycle/Short/Reverse.lean). The following is a quantitative form of the reverse estimate in [Note 02](../../../papers/uniform/GDRC_02.tex).

**Proposition.** Fix $C,q\ge0$. For all sufficiently large $X$ the comparison admits a bound $X+E$ with $b^q E\le X$.

We use the following previously proved estimates.

* For large $t$, the floor $Dt+2D$ at coefficient $2D$ admits a bound $V$ with $2V\le b^t$. See [unphasedExp](../../../zero_cycle/lean/ZeroCycle/Short/Tower.lean).
* A bound $b^u$ at coefficient $c$ gives $b^{4u}$ at coefficient $c+1$ for $u\ge\max(5,c+2)$ and $c\ge0$. In [boost](../../../zero_cycle/lean/ZeroCycle/Short/Boost.lean) take $j=3u$, $v=4u$. The size condition follows from $300u+600<b^u$.
* Take a pivot $K$ and an auxiliary floor $L$ with $X\le K+L$. If $F(x)+c\le K+L$ for $0\le x<K$, and the floor $L$ at coefficient $c+s(K)$ admits a bound $U$, then $K+U$ suffices at floor $X$ and coefficient $c$. Add $K$ to the bounding function and use $s(K+y)\le s(K)+s(y)$. See [pivotRev](../../../zero_cycle/lean/ZeroCycle/Short/Coefficients.lean).

First, by induction on $C$, the floor $b^t$ admits the bound $b^{t+1}$ at coefficient $C$ for all large $t$. For $C=0$, use the pivot $b^t$ with auxiliary floor $Dt+2D$ and the first estimate. For the induction step put $s_0=\lfloor t/16\rfloor-1$. At floor $b^{s_0}$ the induction hypothesis gives $b^{s_0+1}$ at coefficient $C$. Raise twice to obtain $b^{16(s_0+1)}\le b^t$ at coefficient $C+2$. As $Dt+C+1\le b^{s_0}$ for large $t$, the pivot $b^t$ at coefficient $C+1$ now gives $2b^t\le b^{t+1}$. This proves the induction in [Reverse](../../../classification/lean/Classification/Reverse.lean).

For the sharp estimate write $b^m\le X<b^{m+1}$, set $r=q+2$ and $t=m+1-r$. Round **down** to $K=\lfloor X/b^t\rfloor b^t$. Then $X-K<b^t$ and $s(K)\le Dr$. For $x<K$, $s(x)+C\le D(t+r)+C\le b^t$ for large $t$. Use the pivot with $L=b^t$ and the power estimate at the fixed coefficient $C+Dr$. The resulting bound is at most $X+b^{t+1}$ and $b^q b^{t+1}=b^m\le X$. See [Sharp](../../../classification/lean/Classification/Sharp.lean).

## 3. No skipped rows and recovery

Put $y=-1-w$. A negative distance $w$ at $i<P-1$ gives
$$
 y'=F(y)-a-s(P-2-i).
$$
Apply the reverse bound with $X=H$ and $c=-a$, using $f(P-1-i)$ at row $i$. The initial $y$ is at most $H$. A nonnegative $w$ can also produce $y'\ge0$, but then $y'\le s(i)\le H$. A repeat has $y'<0$. Thus throughout $i<P$ one has $y\le H+E$, uniformly in $u$ and $a$. For validity alone [Safe](../../../classification/lean/Classification/Safe.lean) uses the coarser $2y\le P$. In particular the negative branch really fits in one suffix.

When $8(s(i+1)+s(i+2)+2)\le H$ and $i+1<P$, a negative distance becomes nonnegative within two steps. Indeed take $q=1$ so $E\le H/6$. Each digit sum of an argument at most $2H$ is at most $H/8$ for large $h$. If the first step is still negative, substituting the two negative updates gives $w''\ge H/4$. Neither negative input can repeat. See [Recovery](../../../classification/lean/Classification/Recovery.lean).

## 4. Passage and transfer

A repeat requires a nonnegative input and gives $0\le W-P<H+a$. Since $2(H+a)\le P$, a second consecutive repeat is impossible. Thus every row through $P-1$ is visited, with at most one extra step per row. Rows $i<P-1$ always give positions below $B$. At row $P-1$ take the state after any repeat. If $w<0$ the preceding step crossed $B$. Otherwise the next step crosses it. The overshoot is exactly
$$
 v=\begin{cases}
 -1-w&w<0,\\
 P-1-F(w)-a+H&w\ge0 .
 \end{cases}
$$
Consequently $0\le v\le P+H$, with elapsed time between $P-1$ and $2P$. Along an orbit the first crossing is unique, so the formula identifies the output of any first-passage witness. See [Passage](../../../classification/lean/Classification/Passage.lean) and [LastRow](../../../classification/lean/Classification/LastRow.lean).

Going from coefficient $a+1$ to $a$ increases the drift by one. Since $B\equiv1\pmod D$, replacing $B+v$ by $v$ with this new drift preserves the shifted residue. Hence the new input has the same label and is a doubled residue. [Transport](../../../classification/lean/Classification/Transport.lean) reduces the remaining work to proving three interval transfers and a terminal hit for each of the four-block constructions. The broad bound $v\le P+H$ alone does not imply those narrower intervals.
