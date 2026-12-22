# Linear separation from a gap of two in base seven

Let $s=s_7$, $F(x)=x+s(x)$ and $T_e=F+e$. We give a pair whose two nonzero phases select different paths at arbitrarily large scales. The construction records a separation at a specified common time. A different choice of the high prefix produces a [first meeting after one additional step](SevenFirstMeeting.md).

**Theorem.** For every fixed integer $e\ge0$ there are starts $x\to\infty$ with $x+e\equiv2\bmod6$ and integers $R\to\infty$ with
$$
 R\sim\frac67\log_7 x
$$
such that
$$
 \left|T_e^R(x+2)-T_e^R(x)\right|\ge(6/7-o(1))R. \tag{1}
$$
Either order at the end occurs on an infinite subsequence. Both starts belong to the same nonzero doubling cycle modulo 3. Over these $R$ steps every individual displacement on both paths is $7R+O(\log R)$, with the difference of the two displacements at each step bounded by $O(\log R)$.

## 1. Embedding the comparison

Take the sequence $(K,U,c)$ of [SevenDelay](SevenDelay.md), Section 2. Put
$$
 h=K/6,\qquad R=7^h,\qquad P=7R,\qquad d=P-K-1 .
$$
First use $T_d$ on the two starts $R+u$ with $u=U,U+2$. Write $X_i=T_d^i(R+u)$, and set
$$
 X_i=iP+R-1-v_i .
$$
For $-R\le v_i<R$ the exact rule is
$$
 v_{i+1}=
 \begin{cases}
 F(v_i)+1-s(i), & v_i\ge0,\\
 v_i+K-s(-1-v_i)-s(i),& v_i<0 .
 \end{cases} \tag{2}
$$
Indeed the digits after the prefix $i$ have sum $K-s(v_i)$ in the first case and $1+s(-1-v_i)$ in the second. Thus $v_0=-1-u$ and (2) is exactly the delayed comparison of SevenDelay. The shifted residues are $2,4$ modulo 6 since $d\equiv0$ and $U\equiv1$.

Until clock $R$ or an exit at the top, the lower bound $v_i\ge-R$ holds for all sufficiently large levels. On $v_i<0$ put $y_i=-1-v_i$. Then
$$
 y_{i+1}=F(y_i)-K+s(i)=F(y_i)-s(R-1-i).
$$
The initial height is at most $K^2+2$. Any fresh entry coming from $v_i\ge0$ is at most $K$. By the unrestricted reverse estimate of [AnyStride](../../all_bases/notes/comparison/AnyStride.md), (2) there, the peak is $O(K^2)$, which validates the bound by first crossing. The same bound covers the output at clock $R$ on this side.

## 2. Two different outcomes

For the start with no checkpoint, $v_i<i$ through clock $R$. On the last interval $R/7\le i\le R$ apply Section 1 of SevenDelay at $A=R/7$, with the parameter there equal to 1. The half bound at $A$ follows from the theorem of that note, since $R/7$ exceeds the first tested power at all sufficiently large levels. Fresh entries are bounded by $K$. Hence
$$
 v_R\le R/7+o(R),\qquad
 RP+(6/7-o(1))R\le X_R\le RP+R+O(K^2). \tag{3}
$$

For the other start a checkpoint occurs by a time $O(K)$, by the construction of SevenDelay. The exit from a checkpoint in [SevenHand](SevenHand.md), Section 1, forces an output at least $R$ by clock $R$. Write $a$ for the first such clock. At that output $0\le v_a-R\le K+1$ by (2). We verify that this orbit stays within $o(R)$ of $iP$ from $a$ to $R$.

For $i\ge a$ use $w_i=iP-1-X_i$. At clock $a$ this is $v_a-R$. As long as $-P<w_i<P$,
$$
 w_{i+1}=
 \begin{cases}
 F(w_i)-5-s(i-1),&w_i\ge0,\\
 w_i+K+1-s(-1-w_i)-s(i),&w_i<0 .
 \end{cases} \tag{4}
$$
Here $a\ge1$, and in the first case the suffix below $P$ has sum $K+6-s(w_i)$. The phase condition on the clock $i-1$ holds since
$$
 w_i-(i-1)-6\equiv-(X_i+d)\pmod6 .
$$
The nonnegative portions are bounded by a polynomial in $h$ by SevenHand, Sections 2–3, with entries at most $K+1$. To use the estimate on a whole clock interval, begin with the state absent until the first entry. On negative portions $-1-w_i$ has the same reverse form as in Section 1 with added constant $-1$ and entries $O(K)$. The unrestricted reverse bound therefore gives peak $O(K)$. This validates the range of (4) and gives
$$
 X_R=RP+o(R). \tag{5}
$$
All bounds here include the case $a=R$. Equations (3) and (5) prove the claimed separation at drift $d$. Since the choice of the start reaching a checkpoint alternates with the level, both orders occur.

## 3. Returning to the fixed drift

Let $B=7^{2h+2}=P^2$. For large levels $d>e$. Choose the smallest positive integer $M$ of digit sum $d-e$ by filling the low digits with sixes first, and put
$$
 x=MB+R+U .
$$
Both trajectories in Sections 1–2 stay below $B$ through time $R$. For instance, below $B$ an increment is at most $d+12(h+1)$, and the initial size is $R+O(h^2)$. Therefore $T_e$ on these translates acts as $MB+T_d$ on the local coordinate. We have $x+e\equiv2\bmod6$, and
$$
 \log_7 x=2h+2+(d-e)/6+O(1)=7R/6+O_e(h).
$$
This proves (1) and the assertions on the increments. $\square$

The differing behavior depends on the position in the interval. In particular this construction is consistent with [PhaseSymmetry](../../all_bases/notes/common/PhaseSymmetry.md). For the related choice of prefix in [SevenFirstMeeting](SevenFirstMeeting.md) the two phases meet at distinct times. A reduction of all incoming rivers to such pairs remains open.
