# An adaptive code for the decreasing clock

Fix $b\ge2$, $D=b-1$ and let $s$ be the base-$b$ digit sum. Write
$$
                      E(p)=\sqrt{p\log\log(10+p)}
$$
with natural logarithms. We improve the intermediate-prefix bound of [BalancedPrefixes](BalancedPrefixes.md). The final list by itself already has an $O_b(\sqrt p)$ bound there. The intermediate restriction matters when the code is used for a return.

**Theorem.** A tree as in BalancedPrefixes exists for all $p\ge1$ with overhead $O_b(E(p))$. More explicitly, the inputs partition all $p$-digit words by successive prefix-free pieces. At every node the paired output pieces are prefix-free in reverse lexicographic order. Each edge consumes at most $O_b(E(p))$ input digits. At every node, including every leaf, with the accumulated input $x$ and output $y$,
$$
               \big||y|-|x|\big|\ll_b E(p),\qquad
                              s(y)-s(x)\ll_b E(p).                 \tag{1}
$$

For the reverse envelope $R_a(1)$ in [AnyStride](AnyStride.md) at any fixed positive integer stride $q$, this gives
$$
         \boxed{\qquad
               \frac{c_{b,q}a^2}{\log\log(10+a)}
             \le \log_b R_a(1)
             \le \frac{a^2}{2D}+O_{b,q}(a\log(2+a))
                       \qquad(a\to+\infty).\qquad}                 \tag{2}
$$
At fixed coefficient the increasing-clock comparison with ceiling $M$ has a sufficient return length
$$
              M\exp\!\left(O_{b,q,a}
                   \left(\sqrt{\log M\,\log\log\log M}\right)\right)
                     \qquad(M\to\infty) .                           \tag{3}
$$
Here the no-restart and two restart versions are those in Section 4 of [SquareRootReturn](SquareRootReturn.md). In particular a late start at the first coefficient of [GrowthEquivalence](GrowthEquivalence.md) has the linear peak bound using (3) with its initial floor in place of $M$ and a sufficiently large constant in the exponent.

## 1. One input piece and one output piece

Use the partitions, functions, marked ratio $\sigma$ and constant $K$ of [IntervalSplits](IntervalSplits.md) with parameter $l$. Fix an incoming pair $X_0,Y_0$ and use $t_*=X_0-Y_0$. We construct pairs $(x,y)$ of nonempty words such that the inputs partition the length-$l$ words by prefixes, the outputs are prefix-free in reverse order, and
$$
 \begin{split}
          &1\le|x|\le l,\qquad 1\le|y|\le C_b l,\qquad
                            \max(|x|,|y|)\ge l-1,\\
          &\Phi(X_0+|y|-|x|,Y_0+s(y)-s(x))
                         \le\Phi(X_0,Y_0)+C_b .                    \tag{4}
 \end{split}
$$

Use the splitting process on both sides down to depth $l$. The following selections are made alongside it, without changing the probability calculations. An input leaf assigned to a word stands for all its descendants, which are then ignored for selection. An unassigned input leaf at depth $l$ waits at its midpoint.

* When an output interval $J$ of depth $l-1$ is about to split, reserve it for **all** currently unassigned input leaves of depth less than $l$ overlapping it in positive length, and all waiting leaves with midpoint in it. Assign these inputs at once. Section 2 will give a separate suffix for each inside this prefix. At this time each of the shorter input leaves is active and has length at most $|J|$.
* When a waiting input $I$ has its midpoint in an output leaf $J$ with $|J|\le|I|/4$, assign $J$ itself to $I$. Check this immediately when an input starts waiting and after an output split. The closed $J$ lies inside the interior of $I$. A waiting input surviving to the preceding rule therefore has length at most $4|J|$ in that rule.

Use half-open intervals for midpoint choices. All assignments have positive overlap, and an interior point in this overlap follows the same prefixes. Every pair just used satisfies (7) of IntervalSplits. In fact until an input first reaches depth $l$ both prefixes at such a point are active. There cannot already have been an output split from depth $l-1$ at the point, since it would have assigned an input ancestor. After an input reaches depth $l$, along its midpoint the output can split while it has length greater than $|I|/4$. The same sequence of ancestors holds on a positive overlap with the final selected output. This also covers assignment as soon as the input reaches depth $l$.

All input words are assigned. Indeed a waiting midpoint must be treated by the time its output branch reaches depth $l$, and a previously assigned ancestor already accounts for its entire input interval. A small output interval used by the second rule is contained in its assigned input, so no other unassigned input can later meet its descendants. Conversely no unassigned midpoint can occur inside an interval already reserved by the first rule. Reservations of depth $l-1$ are disjoint. These observations give distinct, disjoint output intervals except within one reservation. The order of the disjoint intervals agrees with the spatial order of their input intervals, by positive overlap. Since the output digits are in decreasing order, this is the required reverse order. All input pieces are nonempty when $l\ge2$, taking the input root first in the initial tie.

## 2. Encoding a group of inputs inside one reserved word

Let $S=|J|$ and list the input intervals $I_i$ in this reservation from left to right. They are disjoint, have length at most $4S$ and meet $J$. Their total length is at most $9S$ by allowing an overhang of $4S$ at each end. For their parameters $z_i$ in IntervalSplits at the moment of reservation, that note gives
$$
            |I_i|\ge S e^{-C_b(1+z_i)},\qquad
                 r_i=\left\lceil\max_{j\le i}z_j\right\rceil
                            = z_i+O_b(1).                           \tag{5}
$$
The first assertion uses the upper bound on the log ratio in (7) there. The second uses the bound on decreases at a split. Thus at most $9e^{C_b(1+r)}$ inputs share a given integer $r=r_i$. The integers $r_i$ are nondecreasing.

Append to the reserved output the prefix $0^r1$. Within that group choose distinct words, in decreasing order, of the form
$$
            0^{v_1}1\,0^{v_2}1\ \cdots\ 0^{v_t}1,\qquad
                0\le v_j\le\lceil e^{1+r}\rceil ,
$$
where $t$ is a sufficiently large constant depending only on $b$. There are enough words by (5), and the combined list is prefix-free and has the correct order. Every suffix has digit sum $O_b(1)$ and length $O_b(e^{z_i})$, at most $O_b(l/\log l)$.

To check its cost, changing $X-Y$ by at most $C_b e^{z_i}$ changes $\beta$ by $O_b(1)$ since $(1+B)e^B/l=O(1)$ with $B=\log(l/\log l)$. Along the entire change we therefore have $g'=O_b(e^{-z_i})$. The increment of $Y+g(X-Y)$ due to this suffix is $O_b(1)$, including the increment of $Y$. Together with (7) of IntervalSplits this proves (4), since in the second rule of Section 1 no suffix is needed.

## 3. Controlling the negative length difference

Now use (4) repeatedly while at least $l$ input digits remain. Let $X,Y$ be the accumulated length and digit-sum differences, output minus input. At a node of the tree choose the next code with those initial values. The function $\Phi$ satisfies
$$
 \begin{gathered}
      \Phi(X,Y)\ge X,\qquad
      g(t)\ge-C_b l-(-t)_+u(B),\qquad u(B)\ll_b 1/l,\\
      g'(t)=u(B)\quad(t\le -K l\log(1+B)).
 \end{gathered}                                                     \tag{6}
$$
For $t<0$ the integral up to the start of the linear part costs at most $K l\int_0^B u(z)/(1+z)\,dz=O_b(l)$. This proves the lower bound and explains the choice of a logarithm in the expression for $B$.

Let $L_*=\lceil K l\log(1+B)+D l\rceil$. If a new $X$ falls below $-L_*$, append enough zeros to that output piece to restore $X=-L_*$. There are at most $l$ such zeros on one edge. Whenever $Y\ge-Dl$ this changes $\Phi$ by at most $l u(B)=O_b(1)$, entirely on the linear part of $g$. Otherwise the padded value of $\Phi$ is already nonpositive since $g(t)\le\max(0,t)$. Extending output leaves by zeros does not change the order or prefix separation.

After $j$ edges we have $\Phi(X,Y)\le C_b j$ and $X\ge-L_*$. Also $j(l-1)\le2p+X$, since each edge uses at least $l-1$ digits between the two words. By (6), $X\le C_b j$, whence $j=O_b(p/l)$ for large $l$. For $Y\ge0$ the same bounds give
$$
                  (1-u(B))Y\le C_b(j+l)+u(B)L_* .
$$
Finish a nonempty final piece of fewer than $l$ input letters by digitwise complementation at equal length. This preserves the prefix condition and adds at most $Dl$ to $Y$. It follows throughout the tree that
$$
              |X|\ll_b p/l+l\log\log(10+l),\qquad
                     Y\ll_b p/l+l .
$$
Taking $l=\lfloor\sqrt{p/\log\log(10+p)}\rfloor$ proves (1). The bounded cases use the full complement. All inequalities used to define the final integer tree can also be checked by a finite search at any given integer overhead, independently of how the probability vectors were obtained.

## 4. Return estimates

Use the tree just proved in Sections 1–3 of SquareRootReturn. With an integer overhead $E_0=O_b(E(p))$ covering (1) and the maximum number of input digits per edge, the needed clock length exponent and coefficient there are
$$
 \begin{split}
      n_p&=p+E_0+e,\qquad e=\lceil\log_b q\rceil,\\
      A_p&=E_0+D\left(3E_0+e+\lceil\log_b(D n_p+1)\rceil\right)+2 .
 \end{split}
$$
In particular $n_p-p,A_p=O_{b,q}(E(p))$. To recall why the intermediate lengths suffice, when the remaining input and clock lengths are $m,n$, we have $e\le n-m\le2E_0+e$. The coefficient after subtracting the prefixes is at least $A_p-E_0$. At an intervening spatial pivot with at least $m-E_0$ terminal zeros, the deficit from a single loss is at most $Z=(Dn-A_p+E_0)_+$. If $Z>0$ the inequality $Z+D\lceil\log_b(D n_p+1)\rceil+1\le D(m-E_0)$ holds. Complementation keeps every such lower deficit at most $Z$ until the next assigned interval. With the depth clipped at the pivot, the digit rule on each assigned interval is the same lower inequality at the new coefficient. At a leaf at least one clock remains and its step forces the one-unit target. This is the descending-clock induction of that note, valid for every starting residue of stride $q$.

Consequently any nonnegative lower trajectory $x'\ge x+s(x)+A_p-s(t)$ on the complete decreasing list of that depth reaches $b^p$. This applies to the reverse envelope with restart floor one. Taking $p=\lfloor c a^2/\log\log(10+a)\rfloor$ with $c>0$ sufficiently small proves the lower bound of (2). Its upper bound is unchanged. For (3) take $p$ least with $b^p>M$ and use the clock exponent
$$
        \max\left(p+\lceil(A_p+a)/D\rceil,\
                  n_p+3\lceil\log_b(p+1)\rceil+C\right)
                   =p+O_{b,q,a}(E(p)).
$$
Complementation below the next power boundary gives the descending lower rule on the last $n_p$ digits as in Section 4 of SquareRootReturn. Its restart argument uses only the extra logarithmic padding above. The same substitution in Section 5 there gives the stated late-entry bound, with the fixed-base phase restrictions used in GrowthEquivalence. $\square$

The [integer and numerical checks](verify_adaptive_prefixes.py) test the partition and the prefix order on short instances, and the weighted estimates separately. They do not approximate a long-time limit or certify the asymptotic constants.
