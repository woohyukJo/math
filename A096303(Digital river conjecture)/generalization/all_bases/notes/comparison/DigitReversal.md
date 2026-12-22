# Reversing digit order with sublinear overhead

Let $b\ge2$, $D=b-1$, and let $s(x)$ denote the sum of the base-$b$ digits of $x$. We construct the ordered lists used in [OrderedDigits](OrderedDigits.md) with overhead tending to zero as a fraction of the word length. The construction uses only interval subdivision and a one-variable estimate.

**Theorem.** There is an effective integer bound
$$
 E(r)=O_b\big(r^{2/3}(\log(2r))^{1/3}\big)
$$
such that for each positive integer $r$ there are integers
$$
 b^{r+E(r)}>d_0>d_1>\cdots>d_{b^r-1}\ge0,\qquad
 s(d_j)\le s(j)+E(r). \tag{1}
$$
Thus the two losses, in length and in digit sum, are simultaneously sublinear. The bound is uniform over **all** the input words.

We regard integers as words of specified length, allowing leading zeros. To a word $w$ assign length $|w|$ and digit sum $s(w)$. A family of words is prefix-free when no member begins with a different member. For such a family no continuation can change the order between distinct members in lexicographic order.

## 1. One weighted comparison

Fix an integer $l\ge1$ and real $0<u\le1$. Write $v=1-u$. There is a prefix-free choice of output words $w(z)$, in reverse lexicographic order as $z$ ranges in increasing order over all length-$l$ words, satisfying
$$
 u|w(z)|+v s(w(z))\le ul+v s(z)+2D . \tag{2}
$$

To prove this choose $\tau>0$ with
$$
 \pi_d=\exp[-\tau(u+vd)],\qquad \sum_{d=0}^D\pi_d=1.
$$
Existence and uniqueness follow by strict decrease from $b$ to zero since $u>0$. We have $\tau\ge(\log b)/D$, as all letter costs are at most $D$.

Give each input $z$ a half-open subinterval of $[0,1)$ of length
$$
 \delta_z=\exp[-\tau(ul+v s(z))].
$$
These lengths sum to one by the product rule. Place the intervals **in reverse order**. Independently, form the output intervals by dividing $[0,1)$ from left to right in proportions $\pi_0,\ldots,\pi_D$, and repeating that subdivision in each child. A prefix $w$ has interval length $\exp[-\tau(u|w|+v s(w))]$.

Follow the output intervals containing the midpoint of the assigned input interval. Stop as soon as the output length is at most $\delta_z/2$. This happens in finite time since the largest proportion is below one. The chosen interval lies inside the assigned interval, and its length is at least $\delta_z\exp[-\tau(u+vD)]/2$. Taking logarithms gives (2) since $u+vD+(\log2)/\tau\le 2D$. Containment in disjoint intervals proves both the required order and the prefix property.

## 2. Adapting the weight

Read a longer input in consecutive blocks of length $l$, appending one output word at each step. Write $X$ for the accumulated output length minus input length and $Y$ for the accumulated output digit sum minus input digit sum. Both begin at zero. At a node of this tree the weight for the next block is determined by the already read prefix. Thus two inputs that first differ in a particular block use the very same rule at that block.

Put
$$
 T=36D^2l^2,\qquad
 g(t)=
 \begin{cases}
 t,&t\ge0,\\
 -T\log(1-t/T),&t<0 ,
 \end{cases}
 \qquad
 \Phi(X,Y)=Y+g(X-Y).
$$
Use the weight
$$
 u=g'(X-Y)=\frac{1}{1+\max(0,Y-X)/T}.
$$
When accumulated length is the larger loss, this rule uses $u=1$. When digit sum is the larger loss, it assigns more weight to controlling that sum.

Let the increments be $x=|w(z)|-l$, $y=s(w(z))-s(z)$. From (2),
$$
 ux+(1-u)y\le2D,\qquad
 |x|\le3Dl/u,\qquad |y|\le6D^2l.
$$
Indeed the weighted cost of the output is at most $D(l+2)$. For $u\ge1/2$ bound its digit sum by $D$ times its length, and for $u<1/2$ bound it by twice the weighted cost.

Set $h=x-y$. We have $|h|\le9D^2l/u\le T/(4u)$. Since the reciprocal of $g'$ is $1/T$-Lipschitz, $g'$ stays at most $2u$ on the segment from $X-Y$ to $X-Y+h$. On this segment $0\le g''\le4u^2/T$ on each side of zero, and $g'$ is continuous. Integrating gives
$$
 \Phi(X+x,Y+y)-\Phi(X,Y)
 \le ux+(1-u)y+\frac{2u^2 h^2}{T}\le 7D^2. \tag{3}
$$
The last bound follows since the quadratic term is at most $9D^2/2$.

After $k$ blocks, $\Phi\le7D^2 k$. Also $Y-X\le7D^2lk$ by $x\ge-l$ and the bound on $y$. Thus
$$
 \max(X,Y)\le7D^2k+T\log\left(1+\frac{7D^2lk}{T}\right). \tag{4}
$$
For $X\ge Y$ the potential is exactly $X$. For $X<Y$ the logarithmic term bounds the amount to be added to the potential to obtain $Y$. This proves (4) on every branch.

## 3. A fixed output length

Take $l=\max(1,\lfloor(r/\log(2r))^{1/3}\rfloor)$, $k=\lceil r/l\rceil$. Append $kl-r$ zero digits to each length-$r$ input. This preserves order and digit sum. Apply the construction to the resulting $k$ blocks. At the first block where two inputs differ, their output pieces have opposite order and neither is a prefix of the other. Later choices of the weight do not change that order. Consequently the completed words are also prefix-free and in reverse order.

Let $E(r)$ be $l$ plus a rounded-up upper bound on the right side of (4). Pad every output on the right with zeros to length $r+E(r)$. This too preserves the order and the digit sum. The resulting integers give (1), and (4) proves the asserted rate. $\square$

There is no need to make any exact comparisons of transcendental numbers to find a finite list: an integer upper bound from (4) suffices. One may scan $j=b^r-1,\ldots,0$ and assign the least integer strictly above the previous choice, initially $-1$, with digit sum at most $s(j)+E(r)$. By induction every choice is at most the corresponding integer of any successful list. The existence proof guarantees termination within the length bound. Integer rounding can be made elementary throughout, for example by bounding the logarithm in (4) by the next binary digit length and choosing $l$ of the same order using the binary length of $2r$.
