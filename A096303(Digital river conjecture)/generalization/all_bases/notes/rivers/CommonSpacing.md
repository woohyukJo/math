# Simultaneous separation of distinct rivers at a common cut

Let $b\ge2$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_e(x)=F(x)+e$. Take a fixed nonnegative integer $e$. A phase is the residue of $x+e\bmod m$. All starts are nonnegative integers with $x+e>0$.

**Theorem.** Put
$$
 h=\lfloor\log_b M\rfloor,\qquad l=\log_b h,\qquad
 t=\left\lfloor\frac{l}{(\log_b l)^2}\right\rfloor .
$$
For every sufficiently large $M$ there is a single cut
$$
 M<Y<M+M^{1-1/(128b)}
$$
with the following property. For **every** start $x\le M$ let $z_0(x)$ denote its first point at or above $Y$ and write $z_i(x)=T_e^i(z_0(x))$. If $x,y\le M$ never meet, then for $1\le i\le t$, **every** visit $w$ to the phase of $z_i(x)$ on the entire orbit from $y$ satisfies
$$
 |z_i(x)-w|\ge D l-O_b(l/\log l). \tag{1}
$$
At $i=1$ the error is only $O_b(\log l)$. All the designated visits $z_i(x)$ through $t$ lie in the same short interval as $Y$.

The conclusion is simultaneous in the entire set of starts. It is useful only if nonmeeting pairs exist on the same label. It strengthens the distance estimate of [OrbitNeighborhoods](OrbitNeighborhoods.md) in a longer search interval. There is no uniform error-absorption assertion of the kind proved there.

## 1. A list that cannot be further reduced at bounded cost

Take the parameters of [ModularWords, Section 4](ModularWords.md):
$$
 P=b^a\le Dh/8<bP,\quad k_0=(\lceil\log_2 b\rceil+4)a+2,\quad
 d_0=P-Da-c ,
$$
where $c=3D$ for $b\ge11$ and $30D$ otherwise. Write $p=4D$ or $57D$ respectively. Use as $S_0$ all first exit offsets at $b^{k_0}$ from $[0,d_0+Dk_0)$ under $T_{d_0}$. We have
$$
 |S_0|\le R=\lceil (1+l)^{p+1}\rceil
$$
eventually by the sparse estimate there, since $a=l+O_b(1)$ and $(1+l)^{p+1}$ absorbs the fixed constant and logarithmic factor.

Put $L=\lfloor h/(1+l)^{p+4}\rfloor$. At each stage the options are
$$
 1\le\tau_i\le L,\qquad k_i=k_{i-1}+\tau_i,\qquad
 d_i=d_{i-1}+1-D\tau_i .
$$
The current list consists of offsets after the preceding block. For an option, follow these offsets under $T_{d_i}$ up to the respective first exits at $b^{k_i}$. Replace by the distinct exit offsets if this strictly decreases the size, using any such option. Otherwise, if no option decreases the size, stop before making the choice. At most $R-1$ options have been used. We still have all $L$ choices for the final test block. This is the selection mechanism of [CommonPair](CommonPair.md), applied to all phases together.

Throughout, $RL=o(h)$, the drifts are $P+o(P)$ and the last possible step sizes are at most $d_i+Dk_i=d_0+Dk_0+i=P+o(P)$. All current offsets are in $[0,P+o(P)]$. Thus all trajectories stay inside each new block through any fixed number of initial steps and also through $t+4$ steps.

Write $S$ for the final list before the test. If $v\ne w$ in $S$ have the same residue modulo $m$, then
$$
 |F(v)-F(w)|\ge D l-O_b(\log l). \tag{2}
$$
Indeed the $L$ options for the next drift form a progression of difference $D$. A meeting within a fixed number of steps would identify two exits for that option. Apply [DigitSteering, Theorem 2 and (8)](DigitSteering.md), using $\log_b L=l-O_b(\log l)$. This treats a small first-image gap regardless of the original distance of the inputs.

## 2. Protecting the distances on the following steps

Denote the test drift by $d$ and write $x_j(v)=T_d^j(v)$. For $0\le j\le t+4$,
$$
 x_j(v)=v+jd+O_b((t+4)l), \tag{3}
$$
since every position in that range is $O_b((t+5)h)$ and has digit sum $O_b(l)$. We select one of the $L$ options so that no unequal visit count will give a short distance and the losses at equal counts will be small.

First exclude $d$ for which
$$
 |v-w+jd|\le l^4 \qquad
 (v,w\in S,\quad j\in\{-2,-1,1,2\}).
$$
At most $O(R^2 l^4)=o(L)$ options are excluded. For $|j|\ge3$ the corresponding quantity is at least $P$ for large $h$. Thus (3) gives distances larger than $l^3$ at different steps through $t+4$.

Take $A=b^{\lceil(2p+13)\log_b l\rceil}$. Require every $v+jd$ for $v\in S$, $1\le j\le t$ to have distance greater than $2l^4$ from the nearest multiple of $A$. For each test, modulo $A$ the progression has step $jD$ and repeats after $A/\gcd(jD,A)$ terms. As $\gcd(jD,A)\le j$, the excluded fraction is
$$
 O\big((l^4+j)/A + A/L\big).
$$
After summing over all $Rt$ tests this is still $o(1)$, so a choice satisfying all exclusions exists.

If $|v-w|>l^3$, (3) already gives much more than (1) at equal counts. Otherwise $x_j(v),x_j(w)$ are in the same $A$-block for $1\le j\le t$. Each later step in this range can change their distance by at most $D\log_b A=O_b(\log l)$. From (2) and
$$
 t\,O_b(\log l)=O_b(l/\log l)
$$
we obtain (1) for same-residue pairs at equal counts. At different counts the stronger bound already proved applies without any residue condition.

## 3. Returning to the original rivers

Take $K=\lfloor(1-1/(64b))h\rfloor$, $U b^K$ the first multiple above $M$ and $E=e+s(U)\le P/4$ eventually. As in ModularWords, place the sequence including the chosen test inside $[U b^K,(U+1)b^K)$, this time with no prescribed origin residue. If the test is block $j$, choose a prefix of weight $d_j-E$ and nonzero last digit by filling low digits with $D$ and then one possible partial digit. Use the backward rule $V_{i-1}=V_i b^{\tau_i}-1$. The required length is at most $(d_j-E)/D+2+k_j\le h/8+o(h)<K$. All original paths enter the initial block at offsets below $d_0+Dk_0$: the preceding prefix has weight one less and no block can be skipped by the digit length bound. Every test entrance is therefore in $S$.

Let $Y$ be the beginning of that test block. Nonmeeting original starts have distinct test entrances. At equal subsequent counts the phases agree exactly when the entrance offsets agree modulo $m$. This proves (1) for visits up to step $t+4$ in the test. Earlier points before $Y$ are at least $d$ away from every designated test point. After step $t+4$ all points of the other orbit are farther away as well by (3), the initial range and strict increase. The length bound for the whole placement is $2b^K<M^{1-1/(128b)}$. $\square$

## 4. A necessary and sufficient distance condition

Fix two starts $x,y$ on the same label. For each point $z$ of the first river let $D_y(z)$ be the distance to the nearest point of the second with that phase. The minimum exists since all phases on the label are visited infinitely often. If $x,y$ meet then $D_y(z)=0$ eventually. Otherwise, for **every** phase of this label,
$$
 \limsup_{\substack{z\to\infty\\z\text{ on the first river in that phase}}}
 \frac{D_y(z)}{\log_b\log_b z}\ge b-1 .
$$
Indeed $t$ tends to infinity, so each successful segment includes the prescribed phase. In particular it would suffice to bound this limsup strictly below $b-1$ on just one phase. The proof above gives a lower bound conditional on separation. It does not establish the upper bound.

The [finite examples](verify_common_spacing.py) exercise the rule of reducing the whole list and the condition of injectivity for every next option. Some small examples have no remaining same-phase pairs. In others there are distinct same-phase exits for the short menu, checked both by the exit recursion and by direct iteration. They are not permanent counterexamples.
