# The terminal carry in base seven

Let $s=s_7$ and $F(x)=x+s(x)$. Put
$$
 h=7^\ell-300\ell,\quad H=6h,\quad P=7^h,\quad B=P^2,\quad \ell\ge10000 .
$$
The linear correction to $7^\ell$ simplifies the digit estimates for the final 227 steps. The original [hand argument](SevenTerminal.md) used $\ell^2$ in its place.

## A common point after one carry

At drift $P-H-1$, consider the two input intervals
$$
 [0,7h]\quad\text{and}\quad[P-7^{h-5},P+7h].
$$
For every input $u$ in these intervals with $3\nmid u$, [the entry lemma](../../classification/lean/Classification/Seven/Terminal/Entry.lean) gives a coefficient-one checkpoint by local clock two. The [first passage theorem](LeanSevenExit.md) then gives two possible first outputs. In clock and height coordinates they are $(P-228,P+4)$ and $(P-186,P+8)$.

One step later, using the row origin to measure the positive offset, the two heights are $H-22$ and $H-24$. With $t+1$ steps left, write the update as
$$
 Y'=Y+s(Y)-1-s(t).
$$
The [exit computation](../../classification/lean/Classification/Seven/Terminal/Finish.lean) proves that the first physical position at or above $B$ is $B+u_2$ or $B+u_4$. Here $u_2$ is obtained from $H-22$ with 227 updates and $u_4$ from $H-24$ with 185 updates.

For $Y=H+z$ in the relevant interval,
$$
 s(Y)=6\ell+5-s(1800\ell-1-z).
$$
The last digit sum is at most $\ell/10$. The [bounds and residue calculation](../../classification/lean/Classification/Seven/Terminal/Bounds.lean) put every gain between $29\ell/5$ and $6\ell+4$, with $u_2\equiv1$ and $u_4\equiv3$ modulo six. Consequently
$$
 d'=u_2-F(u_4),\quad 150\ell\le d'\le400\ell,\qquad d'\equiv1\bmod6 .
$$

For any fixed drift $e\le\ell$, the integer $\tau=(P-H-d')/6$ is positive. The [placement and meeting lemmas](../../classification/lean/Classification/Seven/Terminal/Meet.lean) realize $d'$ as the drift after the carry. The point with offset $u_4$ then moves to the one with offset $u_2$ in one step.

## The preceding blocks

The [reduction](../../classification/lean/Classification/Seven/Terminal/Reduction.lean) asks that each of blocks four, three and two send its permitted inputs into the next domain. The following comparisons supply the relevant deadlines.

- [Speed seven](../../classification/lean/Classification/Seven/Fast/Speed.lean) gives height $7T$ by clock $T+2$ at coefficient four from clocks at most two. At coefficients seven and eight the deadline is $T$ from clocks through ten, with entry by clock two required when $T=49$. Here $T$ is a positive multiple of 49. The two allowed residues are 2 and 4.
- At coefficient three, [large inputs](../../classification/lean/Classification/Seven/Early/Trigger.lean) with $x_0+7h+2\ge P/49$ reach $P$ by clock $2P/7$. This complements the [small-input delay](LeanSevenWindow.md). The proof uses an induction from the finite target $7^4$, with the intermediate levels in [SevenEarly](SevenEarly.md).
- At coefficient two, the [signed comparison](../../classification/lean/Classification/Seven/Late/Force.lean) forces a hit by $P$ from any eligible nonnegative input through clock $P/49$. A lagging input can first go negative at clock 23 and return at 24. Translating the next comparison by $P/7$ reduces the exponent by one.
- The [strict-lag estimate](../../classification/lean/Classification/Seven/Lag.lean) gives an endpoint at most $7^n/2$ at clock $7^n$ for $n\ge4$, entry height at most $6n+24$, coefficient one and strict lag at all inputs.

The [independent arithmetic checks](verify_seven_transfers.py) reproduce local deadlines, the lag calculation and an example at $\ell=10000$. For that example the offsets above $H$ are 13613425 and 11094549 and the drift after the carry is 2458897. The inequalities in Lean apply to the entire stated range.
