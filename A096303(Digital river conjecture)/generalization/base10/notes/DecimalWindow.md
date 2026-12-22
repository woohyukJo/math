# Two upper speeds for the decimal unit comparison

Let $F(x)=x+s(x)$ with $s=s_{10}$, and use nonnegative portions of
$$
 x'=F(x)+a-s(i),\qquad 3\nmid x-i+a-1.
$$
Put $P=10^h$, $Q=P/10$. At coefficient 3 every record limit from zero has $f(t)\le t$. At coefficient 4, from any entry of height at most $9P/1000+o(P)$, a hit of $P$ is impossible by clock $2Q+10^{-5}P$ at all sufficiently large scales. Each conclusion allows arbitrary starting clocks, using the last uninterrupted portion to handle restarts.

## 1. Grid comparison

Follow [EightWindow](../../base08/notes/EightWindow.md) with radix ten. For a record limit $f$ on $[0,T]$, let $g(y)$ be its last passage function on $[f(0),f(T))$. On a grid of power-of-ten scale $N$ put $G(i)=10N g(i/N)$. Let $S$ be the digit sum ignoring the radix point on terminating expansions. For $r=7/8$, let $M$ be the continuous mass function with $M(0)=0$ and
$$
 M((j+1)10^{-l})-M(j10^{-l})=r^{s(j)}/L^l,\quad L=1+r+\cdots+r^9 .
$$
Then
$$
 S(G(i))\le S(i)+a-2,\qquad
 M(G(j))-M(G(i))\ge k_a(M(j)-M(i)),\quad k_3=1.28,\quad k_4=1.13 . \tag{1}
$$
The digit inequality includes termination at every terminating level. Indeed [UnitForward](UnitForward.md) bounds all lower coefficients through one by a linear peak in the entry height, so the last passage theorem of [CriticalSpeed](../../all_bases/notes/comparison/CriticalSpeed.md) applies. Both phase rotations and the coefficient change preserve the unit condition under the necessary translations.

For the mass inequality apply Section 1 of [DecimalPassage](DecimalPassage.md) to each fixed interval of levels, counting the ordered last uninterrupted traversals between the two passage times up to an arbitrarily small clock error, as in [SevenWindow](../../base07/notes/SevenWindow.md), Section 2. The factor there exceeds 1.13 at coefficient 4. At coefficient 3 the true relative charges increase by $1/r$ for fixed local coefficient, while the skipped mass factor decreases by $r$. This gives at least $1.13/r>1.28$. Normalization uses $M(10x)=LM(x)$, which also gives the same estimate on each rescaled grid.

Write $(i,v)$ to mean $G(i)\ge v$. A mass step from $(i,v)$ to $(j,w)$ uses
$$
 k_a(M(j)-M(i))>M(z)-M(v)
$$
where $z$ is the largest point below $w$ with digit sum at most $S(j)+a-2$. For the very last step use $z=w$ to give a strict inequality. The [grid verifier](verify_decimal_window.py) checks these rational comparisons and their digit budgets.

## 2. Coefficient three

From $f(0)=0$ use $N=10$ when $f(T)>1$. Successive mass steps are
$$
 (0,0)\to(1,2)\to(2,10)\to(5,14)\to(10,100).
$$
The respective comparison points $z$ are $1.1,3,13.2,20$. Thus $g(1)\ge1$, so no limit from zero exceeds 1 before clock 1.

The translated grid argument in [SevenSpeed](../../base07/notes/SevenSpeed.md), Section 2, now gives the unit upper speed. In detail, if $f(u)\le u$ at a terminating prefix and $b$ is a power of ten with $u/b$ integral and last digit at most 8, then there is no excess over $u+b$ before clock $u+b$. Otherwise translate by $u$ in both coordinates on a last nonnegative excess portion, through a value slightly above $u+b$. No prefix carry occurs before this cut. Rescaling by $b$ gives a limit from zero exceeding 1 before clock 1. Building any terminating point strictly between a proposed time and a larger record by such additions excludes a lead.

## 3. Coefficient four

Suppose the initial height in the limit is at most $9/1000$ and the limit exceeds $47/100$. In addition to mass steps we use unit speed at translated coefficient 3. At $(i,v)$ with $S(v)=S(i)+1$, subtract the position prefix $i/N$ and clock prefix $v/(10N)$ at the corresponding integer scales. The translated rule is at coefficient 3 by digit addition. Hence until a carry the next $b$ position units require at least $10b$ grid units of clock, truncated at a clock carry. This follows by the same last nonnegative excess argument, since the initial record at that time is at most the translated position origin. The verifier checks the absence of carries on the input intervals.

At $N=1000$ use
$$
 (9,0)\to(13,4)\to(15,7)\to(16,10)\to(20,12)\to(21,20)
 \to(30,30)\to(32,33)\to(33,40)\to(40,50)\to(42,70)\to(100,200).
$$
The steps ending at $16,21,33,42$ use unit speed. The mass steps use $z=3.3,6.2,11.2,23,32.2,42,120$ in order.

Rescale to $N=100$ and finish with
$$
 (10,20)\to(18,100)\to(20,101)\to(22,104)\to(23,110)
 \to(30,120)\to(32,123)\to(33,130)\to(40,140)\to(46,200)
 \to(47,200.01).
$$
Unit speed is used at $18,23,33,46$. The comparison points on the remaining steps are $100.3,103.2,113,122.2,132,200.01$. The last bound is strict, so $g(47/100)>0.2+10^{-5}$. A family attaining $P$ by this clock in scaled units would give a subsequential record limit reaching 1 by then, contradicting the bound at this smaller level. $\square$
