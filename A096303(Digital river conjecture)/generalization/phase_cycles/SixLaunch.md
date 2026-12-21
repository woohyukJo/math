# Prescribing the two next trajectories in base six

Let $s=s_6$, $F(x)=x+s(x)$ and $T_d=F+d$. Choose
$$
 h=6^l+11,\qquad K=5h,\qquad P=6^h,\qquad Q=P/6,\qquad d=P-K-4 .
$$

**Theorem.** For all sufficiently large $l$, for every $0\le x\le K+o(h)$ with shifted residue $r=x+d\bmod5$ in $\{1,4\}$, we have
$$
 T_d^{Q+2}(x)=(Q+1)P-1-
 \begin{cases}
 9,&r=1,\\
 7,&r=4 .
 \end{cases} \tag{1}
$$
The $o(h)$ allowance can be any prescribed function of that order. From this point the two trajectories have different comparison phases. The one starting at comparison value 7 follows an exact periodic displacement from the line of speed 6 until its next row repetition.

Thus all dependence on the entry offsets has been removed, including within the individual phases. The meeting of the two different outputs in (1) is a further question.

## 1. Keeping track of the step count

At index $i$ after $j$ row repetitions write the physical position at time $n=i+j+1$ as
$$
 X_n=(i+1)P-1-w .
$$
At $i=j=0$, $w=K+3-F(x)$. On $-P<w<P$ the tentative new value is
$$
 w'=\begin{cases}
 F(w)+4-s(i),& w\ge0,\\
 w+K+4-s(-1-w)-s(i+1),& w<0 .
 \end{cases} \tag{2}
$$
If $w'\ge P$, replace it by $w'-P$ and increase $j$ by one while leaving $i$ unchanged. Otherwise advance $i$ by one. Each operation takes exactly one actual step. The phase on a nonnegative portion is
$$
 2^{-i}(w-i+3)\equiv -2^{j+1}r\pmod5 . \tag{3}
$$

If the initial $w$ is negative then its magnitude is $o(h)$ and it becomes positive on the next step at index 1, still of size $O(h)$. The initial phase is 2 for $r=4$ and 3 for $r=1$. By [SixFirstExit](SixFirstExit.md) the first repetitions leave
$$
 \begin{array}{c|cc}
 r&i&w\\\hline
 4&Q-14&0\\
 1&Q-6&6
 \end{array}
 \qquad(j=1).
$$

## 2. A choice of the exponent

At $i=Q-u$ the first positive-branch update gives $w'=-K+z$ with
$$
 z=F(w)+9+s(u-1).
$$
It gives $z=12$ or $21$ in the two rows above. As long as $u\ge2$ and $w=-K+z$, the negative branch gives
$$
 z'=z+9+s(u-2)-s(K-1-z).
$$
At $u=1$ it gives $w'=z+3-s(K-1-z)$. For $0\le z\le 25$ and $l\ge3$,
$$
 s(K-1-z)=5+s(54-z)
$$
because $K=5\cdot6^l+55$. The list beginning with the first $z$ and ending at $u=1$ is therefore
$$
 \begin{array}{c|l|r}
 r&z\text{ in decreasing order of }u&w\text{ at }Q\\\hline
 4&12,20,20,19,16,19,14,18,25,23,23,22,19&7\\
 1&21,20,17,20,15&9 .
 \end{array}
$$
These values verify all signs and digit ranges. Both trajectories are at $j=1$, $i=Q$ and hence $n=Q+2$. This proves (1).

## 3. The fast trajectory

At $i=Q+t$ the nonnegative update reads $w'=F(w)+3-s(t)$ for $0\le t<Q$. The phase after translation is $r$. For $r=4$ set
$$
 (a_0,\ldots,a_{11})=(7,6,4,5,7,6,-1,5,7,6,4,5),
 \qquad a_{t+12}=a_t .
$$
Then the exact trajectory from 7 is
$$
 w_t=6t+a_t.
$$
Indeed $a_{t+1}=a_t+s(6t+a_t)-s(t)-3$. For $0\le a_t<6$ the digit difference is $a_t$. For $a_t=6,7$ it is $1-5\nu_6(t+1)+a_t-6$. The nonzero order here occurs only at $t\equiv5\bmod12$, when the order is 1. At $a_t=-1$ we have $t\equiv6\bmod12$ and the difference is $4+5\nu_6(t)=9$. Substitution gives the displayed cycle.

The negative displacement $a_t=-1$ is relative to the line, and $w_t$ itself is positive. Since $12\mid Q$, the last input at $t=Q-1$ is $P-1$ and its output is $P+7$. No earlier output reaches $P$. The second repeat therefore occurs at $i=2Q-1$ and leaves $w=7$. Applying the positive and negative branches of (2) gives successively
$$
 \begin{array}{c|cc}
 i&2Q&2Q+1\\\hline
 w&17-K&11 .
 \end{array}
$$
Here $s(K-18)=5+s(37)=7$. Thus in the following interval with coefficient two the fast trajectory starts at local clock 1 with value 11 and phase 3. For $r=1$ the coefficient-three trajectory starts exactly at 9 and has phase 1. No speed-six lower bound for that second comparison is used.

## 4. Locating these two positions in the original problem

For each fixed external drift $e$ the two positions in (1) cover the nonzero classes of $T_e$ on unbounded initial ranges after a common translation. To see this use [SixCarry](SixCarry.md) with its parameter $a=3$ and with outer exponent $h_0=h+1$. Put $P_0=6^{h_0}$, $K_0=5h_0$ and $D_0=P_0-K_0-2$. The required integer is
$$
 \tau=(D_0-2-d)/5=P-1 .
$$
Indeed $D_0=6P-K-7$ and $d=P-K-4$. Also $d>e$ for large $l$. The boundary $Y$ of that construction has $s(Y)+e=d$ and a zero suffix of width $6^{\tau+2}P_0^2$.

Only the transport in Sections 1–2 of SixCarry is needed. More explicitly, [SixReduction](SixReduction.md) through its last interval applies at every sufficiently large outer exponent and gives nonnegative offsets at most $K_0+o(h_0)$ in physical phases $1,4$ at the end of that interval. The sign follows from the last polynomial number of rows as in Section 2 of SixCarry, at coefficient zero. Its remaining intervals have coefficients at most one with the same physical phase set, so the transport to $Y$ preserves this bound and the set. This argument is also given in the proof of the corollary of [SixIntervals](SixIntervals.md). Synchronization at the outer exponent is unnecessary. Since $K_0=K+5$, (1) covers all the offsets at $Y$.

Consequently it suffices for the full base-six assertion to join the two numbers
$$
 (Q+1)P-10,\qquad (Q+1)P-8
$$
under $T_d$ before leaving the above suffix, for an unbounded sequence of $l$. The original positions are obtained by adding $Y$. Their shifted residues are opposite modulo 5, so any such meeting needs a time difference of 2 modulo 4. The extra row repetition in Section 3 is one component of this timing question.
