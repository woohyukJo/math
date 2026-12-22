# A common pair for many drifts if the conjecture fails

Write $D=b-1$, $m$ for its odd part and $T_d(x)=x+s_b(x)+d$. A label is a doubling cycle modulo $m$. The label of a position $x$ at drift $d$ is the cycle of $x+d$. Fix $b\ge2$.

**Theorem.** Put $p=57D$. Suppose that for some fixed drift $e$ there are $q\ge2$ pairwise nonmeeting permitted starts on the same label $\mathcal R$. For every sufficiently large integer $h$ put
$$
 P=b^h,\qquad L=\lfloor P/h^{p+4}\rfloor .
$$
There are $q$ distinct integers in $[0,P+P/h^2]$ and a progression of at least $\lfloor L/3\rfloor$ positive drifts of step $D$ in $[P-P/h^2,P]$ such that, for **every** drift $d$ in the progression,

1. all $q$ integers have label $\mathcal R$ at drift $d$,
2. their orbits under $T_d$ are pairwise disjoint through time $b^{\lfloor L/4\rfloor}$, even allowing different step counts.

The same integers serve for all the drifts. A more precise conclusion below permits multiple successive choices of drift.

This reduces the general conjecture to a finite-horizon problem at unbounded scales. It suffices, for each base, to rule out the stated obstruction with $q=2$ at arbitrarily large $h$. The transfer is one-way. Long disjoint initial segments need not be permanently separate.

## 1. Maps from one boundary to the next

For positive $d$ and $0\le x<b^k$, define $\Phi_{k,d}(x)$ to be the first position at or above $b^k$ on the orbit from $x$, minus $b^k$. The last input is below $b^k$, hence
$$
 0\le\Phi_{k,d}(x)<d+Dk .
$$
If two inputs meet below the boundary, their images agree. Since $b^k\equiv1\bmod D$, the label of an image at drift $d+1$ is the label of its input at drift $d$.

Set $d_0=P-Dh-30D$ and $k_0=2h+2$. Choose any finite sequence $\tau_1,\ldots,\tau_j$ of **positive** integers with total at most $P/h^3$. Recursively put
$$
 k_i=k_{i-1}+\tau_i,\qquad d_i=d_{i-1}+1-D\tau_i .
 \tag{1}
$$
Then $d_i+Dk_i=d_0+Dk_0+i$, each $d_i$ lies in $[P-P/h^2,P]$ for large $h$ and each output is small enough to be an input for every allowed next block. These claims use $b^{k_i}\ge b^2P^2$ and $i\le P/h^3$.

## 2. Every finite sequence can be placed

Let $U_j$ be the base-$b$ repunit with $d_j-e$ ones. This is positive for all sufficiently large $h$. In decreasing order put
$$
 U_{i-1}=U_i b^{\tau_i}-1.
$$
All $U_i$ have nonzero units digit. Thus $s_b(U_{i-1})=s_b(U_i)-1+D\tau_i$ and $s_b(U_i)+e=d_i$. The consecutive intervals beginning at $Y_i=U_i b^{k_i}$ have widths $b^{k_i}$ because $Y_{i-1}+b^{k_{i-1}}=Y_i$. Their local maps up to first exit are precisely $T_{d_i}$, including the step that exits.

The original $q$ starts are below $Y_0$ for large $h$, uniformly in the choices. The digit length of $U_0$ is at most $d_j-e+\sum_i\tau_i=O_b(P)$. Every step from below $Y_0$ therefore has size $O_b(P)+e<b^{k_0}$, and the last such step comes from the preceding block. Since $s_b(U_0-1)=s_b(U_0)-1$, all entry offsets are below $d_0+Dk_0$. Their labels calculated with $d_0$ are $\mathcal R$ because $Y_0+e\equiv d_0\bmod D$.

## 3. Choosing the same survivors before the next drift

Take the entire set $S$ of integers in $[0,d_0+Dk_0)$ of label $\mathcal R$ at drift $d_0$. The actual entries can depend on the whole sequence. This containing set does not.

Let $S_0=\Phi_{k_0,d_0}(S)$ and form $S_i=\Phi_{k_i,d_i}(S_{i-1})$ for each further choice in (1). For every allowed sequence,
$$
 q\le |S_j|\le |S_0|\ll_b h^p\log(2+h).
 \tag{2}
$$
The lower bound follows from Section 2, since equality of two actual exits gives a meeting. For the upper bound apply [the sparse-clock image bound](SparseClocks.md), Section 2. The initial range ends at $P+O_b(h)$ and all its paths remain below $b^{k_0}$ for the first $bP$ steps, by Section 3 of that note. Equal positions at that time give equal exits. Finally the maps $\Phi$ cannot increase the cardinality.

Starting with $S_0$, whenever a continuation with sum of new $\tau$ values at most $L$ strictly reduces the current cardinality, append one such continuation. There are at most $|S_0|$ reductions. The budget for them and one more test is at most
$$
 (|S_0|+1)L=O_b(P\log(2+h)/h^4)<P/h^3 .
$$
Thus every test is realizable. The procedure stops at some $S_j$ for which **every** continuation of cost at most $L$ acts injectively on $S_j$. The labels there are all $\mathcal R$ at drift $d_j+1$, by Section 1 and (1). In particular that conclusion holds for any choice of $q$ members of $S_j$, all lying below $d_0+Dk_0+j\le P+P/h^2$.

## 4. One-step choices give a progression

Choose just one more exponent $\lceil L/2\rceil\le\tau\le L$. The next drift $d=d_j+1-D\tau$ is fixed modulo $D$. The next width is $b^{k_j+\tau}$. Until an orbit reaches this width, each step increases the position by at most
$$
 d+D(k_j+\tau)=d_0+Dk_0+j+1\le2P
$$
for large $h$. Starting below $2P$, the first $b^{\lfloor L/4\rfloor}$ steps stay strictly below the width, since
$$
 2P(1+b^{\lfloor L/4\rfloor})<b^{k_0+\lceil L/2\rceil}.
$$
Any meeting in these steps would contradict the injectivity from Section 3. This proves the theorem.

## 5. The quantifier still needed

A sufficient positive statement is the following. For arbitrarily large $h$, in every progression of the indicated length and location, every pair of offsets in the indicated range on a common label admits **some** drift of that progression giving a meeting by the stated horizon. The drift may depend on the pair. The [random drift estimate](RandomDrift.md) does not reach arbitrary gaps on this scale, and the [prescribed-lag construction](PrescribedLag.md) controls chosen positions. Neither supplies this statement yet.
