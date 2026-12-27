# Splitting the longer of two intervals in reverse lexicographic matching

Fix $b\ge2$, $D=b-1$. For a finite word $x$ in the digits $0,\ldots,D$, write $|x|$ for its length and $s(x)$ for its digit sum. A partition by prefixes means that every word of the prescribed length starts with exactly one of the indicated prefixes. This note proves the local estimate used in [AdaptivePrefixes](AdaptivePrefixes.md). All constants are at fixed $b$, and all logarithms without a subscript are natural.

## 1. Weights and the interval assertion

Let $l$ be a sufficiently large integer. Write
$$
 B=\log(l/\log l),\quad
 \beta(t)=\min\{B,\max(0,\exp(-t/(K l))-1)\},\qquad K>0 .
$$
The constant $K$ will be fixed large enough in Section 3. Define for $0\le z\le B$
$$
 \rho(z)=\log\sum_{d=0}^{D}e^{-zd},\qquad
 \pi_d(z)=e^{-\rho(z)-zd},\qquad \tau(z)=\rho(z)+z .
$$
Thus $\pi$ is a probability vector, $\rho(z)\asymp_b e^{-z}$ and $\tau(z)\asymp_b 1+z$. For $0\le d<D$ put $F_d(z)=\sum_{i=0}^d\pi_i(z)$. Direct differentiation gives
$$
             0\le F_d'(z)\ll_b e^{-(d+1)z}.                       \tag{1}
$$
Indeed the derivative is $\sum_{i\le d<j}(j-i)\pi_i\pi_j$.

For any initial real $t_*$ use the parameter
$$
        t(x,y)=t_*+|y|-s(y)-|x|+s(x),\qquad z(x,y)=\beta(t(x,y)).
$$
Make two partitions of $[0,1)$ by successive splits into $b$ subintervals. The input tree has children in increasing digit order from left to right, the output tree in decreasing order. Both start with the empty word. Split a currently longest interval among the leaves of both trees with depth less than $l$, breaking ties arbitrarily. Stop once all leaves have depth $l$. An interval is identified with its prefix. When splitting a parent of length $S$, use every current leaf in the other partition of length at most $4S$ that overlaps its interior in a positive length. Call these leaves eligible.

**Lemma.** There is a choice of every split satisfying the following assertions. For any eligible pair $(x,y)$ write $z=z(x,y)$ before the split. If the child of digit $d$ has relative length $p_d$ and has positive overlap with that eligible leaf, then
$$
 \begin{array}{ll}
      \log p_d\ge\log\pi_d(z)-C\tau(z)/l&\text{on an input split},\\
      \log p_d\le\log\pi_d(z)+C\tau(z)/l&\text{on an output split}.
 \end{array}                                                       \tag{2}
$$
There is a fixed $\kappa>0$ depending only on $b$ such that
$$
  p_d\ge\kappa e^{-dB}\quad\text{always},\qquad
  p_d\ge\kappa e^{-dz}\quad\text{if the closed child lies in the
                       interior of a single eligible leaf}.         \tag{3}
$$
Moreover, reading the eligible leaves of the opposite partition in spatial order at any split, their parameters $z$ can only **decrease** by a bounded amount, including between nonadjacent leaves. A quantitative version is proved below.

The second inequality in (3) is important for the zero digit's neighbor. The uniform lower bound alone would give a much larger error in (2).

## 2. How to choose the children once the decreases are controlled

Assume that on this parent, at any two eligible interior points in left-to-right order with parameters $z_1>z_2$, we have
$$
         z_1-z_2\ll_b1,\qquad
         z_1-z_2\ll_b(1+z_1)e^{z_1}/l .                           \tag{4}
$$
Fill in gaps in the eligible part by the preceding value, using the first available value on an initial gap and zero throughout if the eligible part is empty. Inequalities (4) still hold. By (1), for every $r<D$ the positive part of $F_r(z_1)-F_r(z_2)$ is at most $C_b(1+z_1)/l$ if $r=0$, and $C_b/l$ if $r\ge1$. The first estimate can use $1+z_2$ as well.

For one point in each of the proposed children, let $z_d$ be its parameter. Regardless of the positions of these points in their required order,
$$
      \sum_{d=0}^{D}\pi_d(z_d)
              =1+\sum_{d=0}^{D-1}\big(F_d(z_d)-F_d(z_{d+1})\big).
$$
Thus in the input order this sum is at most $1+O_b((1+z_0)/l)$, and in the output order it is at least $1-O_b((1+z_0)/l)$. As $\pi_0\ge1/b$, choose a common sufficiently large $C$ so that
$$
 \begin{array}{ll}
    \sum_d\pi_d(z_d)e^{-C\tau(z_d)/l}\le1 &\text{in input order},\\
    \sum_d\pi_d(z_d)e^{ C\tau(z_d)/l}\ge1 &\text{in output order}.
 \end{array}                                                       \tag{5}
$$
This works since $C(1+B)/l\to0$. The bounds hold also if the step function of parameters is interpolated continuously and monotonically across each jump on disjoint neighborhoods shrinking to those jumps. Indeed for two ordered interpolation points giving a decrease one can enclose their values by the endpoints of an ordered decrease of the original step function. The two endpoint values then differ by $O_b(1)$, so the factor in (4) changes by at most a constant. The same argument covers a pair on the same downward interpolation.

Here are details ensuring the pointwise inequalities despite dependence of the children on their own lengths. For a continuous interpolation and a candidate vector of relative lengths in the closed probability simplex, divide the parent in that order. On the closed interval of digit $d$ take the **maximum** of $\pi_d e^{-C\tau/l}$ for an input split, or the **minimum** of $\pi_d e^{C\tau/l}$ for an output split. A zero length uses the point itself. Normalize these $b$ positive numbers to sum to one. The resulting map is continuous on the simplex by uniform continuity on the parent, so it has a fixed point by the Brouwer fixed point theorem. At this point the normalization increases the input bounds or decreases the output bounds by (5). This gives (2) for every point in the respective children.

All normalizing sums are at most $2b$ for large $l$, and each unnormalized value is at least $e^{-dB}/(2b)$. Pass to a convergent subsequence as the interpolation widths tend to zero. Any positive overlap contains an interior point where the prescribed value is eventually unchanged. If the closed child lies inside a single eligible leaf, the entire calculation of its extremum is eventually at that leaf's parameter. Thus (2) and (3) hold, and one may use $\kappa=1/(4b^2)$ independently of $K,C$.

## 3. Drops across a boundary

We prove (4) from (3) at the **previous** splits. The constants in this section depend only on $b$ and $\kappa$, provided $K$ is chosen sufficiently large in those constants. This gives the inductive construction in Section 2, starting with the empty words.

Take two interior points of the interval being split, of length $S$, in distinct eligible leaves of the opposite partition. Compare the two opposite words after the first differing digit. In input splits the opposite order is decreasing. The difference of the parameters $t$ at the right and left points is bounded above by
$$
             O_b(1)+D N_+ + N_0 ,
$$
where $N_+$ counts nonzero suffix digits on the **left**, $N_0$ zero suffix digits on the **right**. Indeed each digit contributes $1-d$ to the output length minus digit sum. In output splits, the opposite order is increasing and the sign in $t$ is reversed. Now $N_+$ counts nonzero suffix digits on the **right**, $N_0$ zero suffix digits on the **left**. The first differing digit costs at most $D$ in both cases.

For every digit counted by $N_+$ its zero sibling is between the two points. These siblings are disjoint and have length at least $\kappa S$ by (3) and the longest-interval rule, since every earlier split parent had length at least $S$. Thus $N_+\le1/\kappa$.

For every digit counted by $N_0$ its digit-one sibling is between the points. These siblings are again disjoint. We claim each has length at least
$$
                         c_b e^{-z_*} S,                            \tag{6}
$$
where $z_*$ denotes the **current** parameter at the point whose zeros are being counted. To see this, let that zero have been produced in a split of length $R S$, $R\ge1$. At that earlier split the ancestor of the present interval was an active leaf, hence had length between $S$ and $RS$. The entire closed digit-one sibling lay inside its interior because it lies between two interior points of the present interval. Thus its length was at least $\kappa RS e^{-z'}$ with $z'$ the parameter at that earlier pair of prefixes.

By (3), all child ratios are at most $1-\kappa e^{-B}$, using digit zero or digit one among the other children. From the two earlier prefixes up to the current ones, the total number of additional digits is at most
$$
              2+2\kappa^{-1}e^B\log R .
$$
Indeed each initial length was at most $RS$. All intervening parents had length at least $S$, and a last child may be smaller. The bound follows by multiplying the upper bounds on the ratios. Each digit changes $t$ by at most $D$. The global Lipschitz constant of $\beta$ is $(1+B)/(Kl)$. Since $(1+B)e^B/l$ is bounded, we may choose $K$ so large that
$$
                      |z'-z_*|\le1+\tfrac12\log R .
$$
It follows that $\kappa RS e^{-z'}\ge(\kappa/e)\sqrt R\, S e^{-z_*}$, proving (6). The length of the enclosing interval now gives $N_0\ll_b e^{z_*}$.

We conclude that any increase of $t$ between the original two points is at most $O_b(e^{z_*})$. The global Lipschitz bound gives a decrease of $\beta$ of at most $O_b(1)$, since $z_*\le B$. Using the derivative bound $(1+\max(z_1,z_2))/(K l)$ on this segment gives the second assertion of (4) as well. This proves the lemma. $\square$

## 4. A quantity bounded along any matching pair

Put
$$
   u(z)=\rho(z)/\tau(z),\qquad
   g(t)=\int_0^t u(\beta(s))\,ds,\qquad
   \Phi(X,Y)=Y+g(X-Y).
$$
We have $0\le g'\le1$, $g(t)=t$ at $t\ge0$ and $g'$ has Lipschitz constant $O_b(1/l)$. Indeed $|u'(z)|\ll_b e^{-z}/(1+z)$ from the definitions. Also $\log\tau(\beta(t))$ has Lipschitz constant $O_b(1/l)$.

Use any $X_0,Y_0$ with $X_0-Y_0=t_*$ and at a pair of current prefixes write
$$
     X=X_0+|y|-|x|,\qquad Y=Y_0+s(y)-s(x),\qquad
            \sigma=\log(|J|/|I|),
$$
where now $I,J$ denote the intervals of the input and output prefixes and their bars are lengths in $[0,1)$. Consider the pairs of ancestors at one interior point, including a prefix of depth $l$ while it waits. Stop considering this pair if an opposite leaf of depth $l$ has length greater than four times the interval about to be split at the point. Up to this stop there is a constant $M=O_b(\tau(\beta(t_*)))$ with
$$
      \Phi(X,Y)+\frac{\max(\sigma,-M)}{\tau(z)}
                         \le\Phi(X_0,Y_0)+O_b(1) .                  \tag{7}
$$
Here $z=\beta(X-Y)$ and also $\sigma\le M$. All assertions use the same constants on all paths.

In fact the number of digits added is at most $2l$, so every $\tau$ used is within a fixed factor of the initial $\tau$. Take $M$ a sufficiently large fixed multiple of the initial value. Before an input split $\sigma\le\log4$ by eligibility. The input bound in (2) shows that $\sigma$ after this split is at most $M$. It cannot increase on an output split. Write $\bar\sigma=\max(\sigma,-M)$. In either split let $\epsilon=-1$ for input and $+1$ for output, so the changes of $X,Y$ are $\epsilon,\epsilon d$. Then
$$
          \bar\sigma'-\bar\sigma\le
                       -\epsilon(\rho(z)+zd)+C\tau(z)/l .
$$
For input the clipping can only reduce the increase. Before an output split $\sigma\ge-\log4$. Thus clipping the new value to $-M$ still gives the inequality by the choice of $M$.

The change of $\Phi$ is $\epsilon(\rho(z)+zd)/\tau(z)+O_b(1/l)$ by the derivative bound on $g'$. Replacing the denominator in the term $\bar\sigma'/\tau(z)$ by its new value costs only $O_b(1/l)$ since $|\bar\sigma'|\le M$. The two first-order terms cancel, so summing over at most $2l$ splits proves (7). In particular $\Phi(X,Y)\le\Phi(X_0,Y_0)+O_b(1)$ and $|J|/|I|\le\exp(O_b(1+z))$ on every pair used in (7).

The [finite checks](verify_adaptive_prefixes.py) test the direction of both orders, the time spent in the two ancestral intervals, the conditional digit ratios and the cancellation. Existence of the subdivisions uses the argument above, not numerical convergence to a fixed point.
