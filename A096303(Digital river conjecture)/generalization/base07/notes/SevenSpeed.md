# A unit speed bound one coefficient above the threshold in base seven

Use $s=s_7$, $F(x)=x+s(x)$. We prove that for
$$
 x_{i+1}\le F(x_i)+2-s(i),\qquad x_i-i+1\equiv(-1)^i p\pmod6,\quad p=2,4, \tag{1}
$$
nonnegative paths with entries at arbitrary clocks of height at most $H$ satisfy
$$
 x_i\le i+O(1+H+\log(2+i)). \tag{2}
$$
The first coefficient admitting growth at the scale of the clock here is 1. We use the alternating weights of [SevenCost](SevenCost.md) and a digit argument to control coefficient 2. The passage from a limiting graph to (2) will then use [LogarithmicError](../../all_bases/notes/comparison/LogarithmicError.md).

## 1. Pushing a passage time past 2

Write $S$ for the digit sum of a nonnegative terminating base-seven expansion, ignoring the radix point. Let $M$ be the digit mass of [DigitDelay](../../all_bases/notes/comparison/DigitDelay.md), $r=6/7$, $L=1+r+\cdots+r^6$. Suppose $H_0$ is increasing on $[0,1]$, with
$$
 \begin{aligned}
 M(H_0(y))-M(H_0(x))&\ge\kappa\big(M(y)-M(x)\big)\qquad(x<y),\\
 S(H_0(x))&\le S(x)+1
 \end{aligned} \tag{3}
$$
for some $\kappa>1$. The second condition includes termination of the image for every terminating $x$. We claim $H_0(1)>2$.

Measure levels in units of $1/49$ by putting $h(u)=49H_0(u/49)$ on $[0,49]$. Both inequalities (3) are unchanged by this scaling. We will obtain $h(31)\ge98$. There are two elementary rules, applied at integers $u$ with $S(u+1)=S(u)+1$ and at integer lower bounds $v$ on $h(u)$.

* If $S(v)=S(u)+1$, then $h(u+1)$ is at least the next multiple of seven strictly above $v$. Indeed $M(v+1)-M(v)=r^{S(v)}<r^{S(u)}$. Thus $h(u+1)>v+1$, and before the next multiple of seven every point above $v+1$ has digit sum greater than $S(u)+2$.
* If $S(v)=S(u)$ and the units digit of $v$ is at most 5, then $h(u+1)\ge v+2$. Otherwise $z\mapsto h(u+z)-v$ on $[0,1]$ satisfies (3), since there is no carry from adding $0\le z\le1$ to $u$ or adding a number in $[0,2)$ to $v$. In the mass inequality the two prefix factors are both $r^{S(u)}$. Apply the first bound of (5) in DigitDelay at the power 1. Its proof includes this power on a closed domain by using the ratios at $1,1/7,1/49,\ldots$ in the same minimum argument. This contradicts $h(u+1)<v+2$. The hypotheses there hold since $r^2L\ge1$ and $r^3+\cdots+r^6\ge r$.

The first bound of DigitDelay also gives $h(7)\ge14$. The first rule successively gives
$$
 h(8)\ge21,\quad h(9)\ge28,\quad h(10)\ge35,\quad
 h(11)\ge42,\quad h(12)\ge49 .
$$
We have $h(14)\ge50$. Otherwise its digit sum is at most 3 and it lies in $[49,50)$, hence is at most $49+2/7$. This is impossible since
$$
 M(14)-M(12)=r^6+r^7>r(1+r)/L=M(49+2/7)-M(49).
$$
At $14,50$ the sums agree. The second rule gives $h(15)\ge52$, and the first gives $h(16)\ge56$.

Now use $r^4+\cdots+r^8>r^2+r^3$. Since $M(21)-M(16)=r^4+\cdots+r^8$ and $S(56)=2$, we have $h(21)>58$. The digit budget at 21 is 4, so $h(21)\ge63$. The second and first rules in turn give
$$
 h(22)\ge65,\qquad h(23)\ge70 .
$$
Similarly $M(28)-M(23)=r^5+\cdots+r^9>r^4+r^5$ and $S(70)=4$. Thus $h(28)>72$, which gives $h(28)\ge77$ by the digit budget of 5. The first rule gives $h(29)\ge84$, $h(30)\ge91$, $h(31)\ge98$ as claimed. Strict increase finishes the proof.

## 2. No lead in a limiting graph

Use a record limit $f$ as in [CriticalSpeed](../../all_bases/notes/comparison/CriticalSpeed.md) for (1) from $f(0)=0$, on a bounded clock interval $[0,A]$. Its last passage function $g$ satisfies
$$
 S(g(y))\le S(y)+1 \qquad(0\le y<f(A),\ y\text{ terminating}). \tag{4}
$$
Here is the justification for the aligned residue restriction. In the proof of Section 2 of CriticalSpeed the translation of clock and position by multiples of a large power of seven preserves the normalized residue up to interchange of 2 and 4. This follows by reduction modulo 6 since every power of seven is 1 there. At any coefficient at most zero, a floor $H\to\infty$ gives peak $O(H)$ by [SevenHand](SevenHand.md), Section 3, using the least power of seven covering the floor. No such coefficient can have a nonconstant record limit from zero. Hence in the proof of the last passage theorem every translated coefficient is at least 1, giving termination and (4) also for the upper inequality.

If the record ever exceeds 1 before clock 1, then $g(1)<1$. On $[0,1]$ the function $H_0=7g$ satisfies (3) by (4) and (9) of SevenCost. Thus $7g(1)>2$. But a terminating number below 1 of digit sum at most 2 is at most $2/7$, a contradiction.

This argument extends to every grid interval. Suppose $u$ is an integer multiple of a power $B=7^{-j}$, $j\ge0$, and $f(u)\le u$. Assume the units digit of $u/B$ is at most 5. On the approximating paths at scale $P=7^h$, subtract $uP$ from clock and position. Through the next $BP$ input clocks the position prefix cancels the clock prefix exactly for excesses in $[0,2BP)$ because adding $B$ to $u$ does not cause a carry.

Suppose $f(t)>u+B$ for some $t<u+B$. For a fixed $0<\delta<1/2$ with $u+(1+2\delta)B<f(t)$, stop the approximating path at its first attainment of $(u+(1+\delta)B)P$. This occurs after clock $uP$ but by clock $tP+O(1)$. Retain the last uninterrupted portion at or above $uP$ after that clock origin up to the attainment. Its initial excess is $o(P)$ by the record bound at $u$ or by crossing. Clock and state translation, followed by rescaling with $BP$, gives a record limit from zero exceeding 1 before clock 1, which has just been excluded. The argument works as well if $f(t)>u+B$ for some $t<u+B$ at the end of the available clock interval.

It follows that $f(t)\le t$ throughout. Indeed if $f(t)>t$, choose a terminating $v$ strictly between these numbers. Add its digits from the highest place down one unit at a time, never carrying. Powers $B>1$ are also allowed in the preceding argument by rescaling the original paths. At each partial sum $u$ reached by clock $t$ the bound $f(u)\le u$ propagates to the next sum when that sum is at most $t$, by continuity. At the first next sum above $t$ the same argument bounds $f(t)$ by that sum, at most $v$. This is a contradiction.

## 3. Finite clocks

In the block criterion of LogarithmicError take speed $1$ and the cut $\beta=6/7$. The limiting upper bound just proved rules out any first hit of the upper position by clock $\beta$ on the scaled unit interval from entries of height $o(1)$. On the remaining subblock the translated coefficient is at most $2+1-6=-3$, where SevenHand gives the required linear peak. Translations preserve the aligned residue condition as in Section 2. The proof of the block criterion therefore gives (2), including arbitrary restarts. $\square$
