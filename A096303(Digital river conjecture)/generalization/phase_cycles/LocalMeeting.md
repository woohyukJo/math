# Equal-time coalescence for almost every translate in every base

Fix $b\ge2$, write $b-1=2^\alpha m$ with $m$ odd, and let $T_e(x)=x+s_b(x)+e$ for a nonnegative integer $e$. A meeting at equal times means $T_e^i(x)=T_e^i(y)$ for some $i\ge0$. Once it occurs the two paths agree at every subsequent equal time.

**Theorem.** For every fixed $e\ge0$ and every fixed positive gap $h$ the set
$$
 \{x\ge1:\ \exists i\ge0,\ T_e^i(x)=T_e^i(x+h)\}
$$
has natural density 1 if $m\mid h$ and is empty otherwise.

Quantitatively, for $X$ sufficiently large put
$$
 w=\lfloor\tfrac14\log_b\lfloor\log_b X\rfloor\rfloor,\qquad
 n=\lfloor w^{1/7}\rfloor .
$$
For every $h\ge1$ with $m\mid h$,
$$
 \frac1X\#\{1\le x\le X:T_e^n(x)\ne T_e^n(x+h)\}
 \ \ll_{b,e}\ (1+h)(\log\log X)^{-1/14}. \tag{1}
$$
Here $X$ can be taken to be an integer. All results concern the actual deterministic maps. There are no hypotheses on comparison thresholds or on the existence of a synchronizing word.

For example, almost all decimal translates $x,x+9$ meet at equal times. The theorem does not settle the different-residue question for $x,x+3$ when those two starts lie on the same doubling cycle. In that situation the counts would have to differ.

## 1. A finite-window coupling

Write $x_i=T_e^i(x)$ and $z_i=T_e^i(x+h)-x_i$. Then
$$
 z_{i+1}=z_i+s_b(x_i+z_i)-s_b(x_i),\qquad z_{i+1}\equiv2z_i\pmod{b-1}.
$$
The congruence proves impossibility when $m\nmid h$.

Assume $m\mid h$ and put $L=\lceil\sqrt n\rceil$, $B=b^{\lceil2\log_b n\rceil}$. Suppose temporarily that $x$ and possibly the drift are sampled from a distribution for which $(x_0,\ldots,x_{n-1})\bmod B$ has distance at most $\epsilon$ in total variation from independent uniform residues. Couple these vectors to agree except on an event of probability at most $\epsilon$. For instance first sample their common probability masses, with the remaining masses sampled separately.

Extend each independent uniform residue to an independent sequence of uniform digits on its high side. Use these independent sequences in the signed version of the process in [CarryProcess](CarryProcess.md), starting from $Z_0=h$. At step $i$ the new sequence is independent of $Z_i$. For positive gap $g$ the increment in digit sum has distribution $\xi_g$. For negative gap $-g$ it has distribution $-\xi_g$ by translation of uniform digits.

When the two residue vectors match, the gap process agrees with $z_i$ until the low digits produce a carry or borrow beyond $B$. Precisely, if the independent residue is $r_i$ and $0\le r_i+Z_i<B$, all high digits cancel from the difference of digit sums. If $|Z_i|<L$, the chance of a failure of this inequality at this step is at most $L/B$, by uniformity conditional on the previous **independent** sequences. This estimate is taken without conditioning on the event of successful coupling.

Using (2) and (3) of CarryProcess, and counting the first failure of agreement, we obtain
$$
 \Pr(z_n\ne0)\le
 \epsilon+\Pr(|Z_n|>0)
 +\Pr\!\left(\max_{i\le n}|Z_i|\ge L\right)+\frac{nL}{B}
 \le \epsilon+O_b((1+h)/\sqrt n). \tag{2}
$$
If $h\ge L$ the bound is immediate after adjusting the constant.

## 2. Deterministic consequences

Take $x$ uniform on $0,\ldots,X-1$. By Section 3 of [LowDigits](LowDigits.md) we have $\epsilon=o(w^{-1})$. Equation (2) proves (1) upon shifting the sampled interval by one, a change of probability at most $1/X$. The density assertion follows.

A whole short interval can also be considered at once. If $l=l(X)=o((\log\log X)^{1/14})$, then for a fraction tending to 1 of the starts $x\le X$, all the integers in $[x,x+l]$ in any one residue class modulo $m$ have the same $n$th iterate. Indeed apply (1) only to consecutive pairs spaced $m$ apart and sum the errors over the $O(l+1)$ translated starting indices. Distinct residues cannot have equal iterates at equal times. Thus such intervals of length at least $m-1$ have exactly $m$ distinct images at that time.

For the application with varying drifts take independent integers $x,d$ uniform on $[0,3J)$ and $[J,2J)$, respectively. Use $w=\lfloor(\log_b J)/2\rfloor$, $n=\lfloor w^{1/7}\rfloor$ instead. Now Section 2 of LowDigits and the same coupling give
$$
 \Pr(T_d^n(x)\ne T_d^n(x+h))
 \ \ll_b\ (1+h)(\log J)^{-1/14} \qquad(m\mid h). \tag{3}
$$
This estimate will be used at a deliberately chosen distant boundary in [the counting argument](SparseBoundary.md). $\square$

## 3. What the density statement leaves open

The order of the quantifiers is essential. Equation (1) estimates the fraction of exceptional **starting positions** in a long interval, for a specified gap. It is not a statement about the frequency of good positions sampled along one river, nor a statement that every pair with the same residue meets. A set of zero natural density could still contain every point on a particular orbit. Several results in this directory give stronger conclusions on individual labels by separate arguments.
