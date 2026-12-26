# The smallest positive shift preserving the phase

Let $b\ge2$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $T_e(x)=x+s(x)+e$. Assume $x\ge0$ and $x+e>0$. The phase is $x+e\bmod m$ and the label is its doubling cycle. A color is an arbitrary value $c(x)$ with $c(T_e(x))=c(x)$ on permitted starts. In particular $c$ may be the meeting class under $T_e$, with different iteration counts allowed.

**Theorem.** If $c$ is also invariant under $T_{e+m}$, then $c$ is constant on every label. The second invariance need only hold on all sufficiently large integers. The statement applies separately to any one label. The shift $m$ is the smallest positive change of drift preserving each phase. Compare the sufficient large shift of [SparseControl, Section 3](SparseControl.md).

More precisely, let
$$
 H=2+e+D\lceil\log_b(M+2)\rceil .
$$
There is a constant $C_b$ such that if two permitted starts at most $M$ of the same label have different colors, then for all sufficiently large $H$ there is a point $x$ of that label with
$$
 M<x<M+H^{C_b},\qquad c(T_e(x))\ne c(T_e(x)+m). \tag{1}
$$
This is a statement about differences **at images**. The mere existence of an edge changing color need not make its left endpoint an image.

## 1. Passing a change to an earlier input

Call $w$ a change if $c(w)\ne c(w+m)$. Suppose $w$ is large, and the second invariance holds for all inputs in $[w-2H,w]$ of the relevant label, with $T_e(z)-z\le 2H-m$ for $z\le w+m$ and $H\ge 2m+2$. In the argument below we may take $w>4H$.

On the input progression of spacing $m$ whose phase doubles to $w+e\bmod m$, take the first input with image strictly above $w$. This exists by strict forward motion and the first permitted input has image at most $e+2m\le w$. The two consecutive inputs $x,x+m$ at the crossing satisfy
$$
 T_e(x)\le w<T_e(x+m),\qquad w-2H<x\le w .
$$
The lower bound on $x$ follows from $T_e(x+m)\le x+2H$. The first crossing occurs no later than the first input above $w$, so both inputs are at most $w+m$.

By [RisingEdges](RisingEdges.md) the image gap is $m$ or $2m$. In fact $T_e(x+m)-T_e(x)=2m-Dk$ where $k$ is the number of carries in adding the single digit $m$ to $x$. The image $T_e(x)$ cannot be $w$, by the second invariance. Both images have the phase of $w$, so necessarily
$$
 T_e(x)=w-m,\qquad T_e(x+m)=w+m .
$$
Consequently
$$
 w=T_{e+m}(x),\qquad c(x)=c(w),\qquad c(x+m)=c(w+m).
$$
In particular $x$ is another change on this label, strictly below $w$. The first gap is $2m$, so **there was no carry** and $x\bmod b<b-m$. We do not require uniqueness of the input $x$. Every predecessor obtained this way has the same deterministic successor under $T_{e+m}$.

## 2. Stopping the backward chain

Suppose (1) fails throughout $(M,M+H^{C_b})$ on this label. Since $c(x)=c(T_e(x))$, the second invariance holds there. Put $M_1=M+10H$. Apply [IndividualWords](IndividualWords.md) at drift $e+m$, cut $M_1$, and the single residue $b-1\bmod b$. There is a number $U$ with $M_1<U<M+H^{C_b}/2$ such that every orbit from a permitted start at most $M_1$ under $T_{e+m}$ visits the digit $b-1$ strictly between $M_1$ and $U$. Indeed the height parameter there is $O_b(H)$ and we take $C_b$ larger than its exponent by a fixed amount. On the whole interval up to $M+H^{C_b}$ the step of $T_e$ is at most $H+O_b(\log H)\le2H-m$ for large $H$.

There is a change $w$ with $U<w<M+H^{C_b}-2H$. To see this, on each of the two original orbits first pass $U$ and then advance at most the period minus one further steps to visit the same chosen phase. Both resulting points are at most $U+2mH$. Their colors differ and their difference is a multiple of $m$. The chain of edges of spacing $m$ between them contains a change on the label.

Apply Section 1 repeatedly while the current change exceeds $M_1$. All predecessor inputs are above $M$, so the required invariance is available. The chain decreases strictly and terminates at a change at most $M_1$. In reverse order these points form a piece of one orbit of $T_{e+m}$ passing from at most $M_1$ to above $U$. Every input on this piece has units digit below $b-m$. This contradicts the occurrence of $b-1$ in $(M_1,U)$. This proves (1), hence the theorem. $\square$

## 3. A local criterion with unequal times

At any fixed drift $e$ and label, the following two assertions are equivalent.

* All permitted starts on the label meet.
* For arbitrarily large $M$, every $x$ of the label in $(M,M+H^{C_b})$ satisfies
$$
 x\ \text{and}\ T_e(x)+m\ \text{meet under }T_e.
$$

The forward implication uses the phase of the second point, which is twice that of $x$. The reverse implication follows from (1) with colors the actual meeting classes, since $x$ and $T_e(x)$ have the same color. A finite proof of these local meetings at each of an unbounded sequence of cuts would suffice. The result does not assert that such meetings occur. In particular the use of the second drift in Section 1 is conditional, while the single-digit occurrence theorem for that drift is unconditional.

The [crossing checks](verify_individual_words.py) test the forced-predecessor identities on short phase progressions.
