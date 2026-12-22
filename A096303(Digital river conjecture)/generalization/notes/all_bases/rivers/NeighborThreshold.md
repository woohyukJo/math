# A density threshold for nonmeeting neighbors

Fix $b\ge2$ and a drift $e\ge0$. Put $D=b-1$, let $m$ be its odd part, and write $T_e(x)=x+s_b(x)+e$. Use permitted starts $x\ge0$ with $x+e>0$. Let $\tau$ be the number of cycles of doubling modulo $m$, including the zero cycle. Write $R_b(e)$ for the number of meeting classes, possibly infinite. A pair meets when **some** two iterates agree, with independent step counts.

Let $X=b^h$ and define
$$
 p_h=\frac1X\#\{0\le x<X-m:\ x+e>0,\ x\text{ and }x+m\text{ do not meet}\}.
$$
Then
$$
 \boxed{\displaystyle
 \liminf_{h\to\infty} h p_h\ \ge\ \frac{2}{D}\big(R_b(e)-\tau\big).} \tag{1}
$$
In particular the conjecture at $(b,e)$ is equivalent to
$$
 \liminf_{h\to\infty} h p_h<2/D .
 \tag{2}
$$
This strict threshold is sufficient. We do not claim it is optimal. The actual value of $p_h$ is zero at every height if the conjecture holds.

## 1. Visits in a short interval

The shifted residue doubles modulo $m$ at each step. All labels occur and distinct labels never meet. For each cycle $\mathcal R$ of length $l$ choose a finite set of $q_{\mathcal R}\ge1$ pairwise disjoint orbits of this label. Such a choice is possible up to the number of its meeting classes. All chosen starts are fixed while $h$ increases. We count each label separately.

Set $\mu=D/2$. Among the integers in $[0,X)$, only $o_b(X/h)$ have digit sum exceeding $\mu h+h^{7/8}$. Indeed a uniform integer has $h$ independent uniform digits, including leading zeros. The fourth central moment of their sum is $O_b(h^2)$, by expanding and using independence and centering. The tail fraction is therefore $O_b(h^{-3/2})$.

Fix a label, set $A_h=\lceil\mu h+h^{7/8}\rceil+e$, and tile $[0,X)$ by intervals of $lA_h$ consecutive integers. Discard any final incomplete interval and those starting at or before the greatest chosen start. For each remaining interval $[u,u+lA_h)$ require that every integer in
$$
 [\max(0,u-Dh-e),u+lA_h)
$$
have digit sum at most $\mu h+h^{7/8}$. Each exceptional integer spoils at most $O_b(1)$ intervals, so $(1-o(1))X/(lA_h)$ intervals remain.

Each selected orbit enters each retained interval with position at most $u+A_h-1$. Indeed it grows strictly and its last input below $u$ is at least $u-Dh-e$ by the crude digit bound. The improved bound therefore applies to that input. The first $l$ positions starting with this entry all lie in the interval since each further step from within it is at most $A_h$. Their shifted residues cover the entire cycle.

## 2. Counting changes of class

For each of the $l$ residues of this label, list the positions with that shifted residue in increasing order inside the interval. They are spaced by $m$. The list contains at least $q_{\mathcal R}$ different meeting classes by the preceding visits. Consequently at least $q_{\mathcal R}-1$ consecutive pairs have different classes. The contribution of this label to $X p_h$ is at least
$$
 (1-o(1))\frac{X}{lA_h}\,l(q_{\mathcal R}-1).
$$
Different labels count disjoint pairs even though the tilings need not agree. Sum and use $A_h/h\to D/2$. This yields (1) by taking all classes when finite, or arbitrarily many when infinite. The converse for (2) uses the fact that the two neighbors have the same label. $\square$

## 3. The quantitative gap

One may replace $p_h$ by the minimum over finite horizons $N$ of the fraction for which no pair of iterates of orders at most $N$ agrees. At each fixed $h$ there are only finitely many pairs, so their meeting witnesses, when they exist, have a finite maximum order. This observation gives no computable stopping bound.

Any upper estimate below the threshold along a subsequence suffices, even if obtained by exhibiting only selected finite meetings. The [uniform local result](UniformWindows.md) currently gives $p_h\ll_b(\log h)^{-1/14}$ by testing just equal-time meetings. This is much larger than $1/h$. In particular, a vanishing density of exceptional starts does not settle (2). Equal-time failure alone could also occur for neighbors that meet at different times.
