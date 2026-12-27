# Finite clocks, sparse entries and the largest lag over all time

Let $b\ge2$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$, and fix any positive integer $q$ and any integer $a$. With $P=b^h$ set
$$
 B=qP,\qquad d=B-Dh-q+1-a,\qquad
 X_{n+1}=F(X_n)+d,\qquad Y_n=X_n-nB .
$$
Take $h$ large enough that $d>0$. We compare this actual river with a row of width $B$. A decrease of $Y$ by $B$ means one row of additional lag.

**Theorem.** There exist an integer $K\ge0$ and constants depending only on $b,q,a$ with the following properties, for all sufficiently large $h$.

1. For every $X_0\ge0$ and every finite interval $0\le n_0\le n_1$,
   $$
   Y_{n_0}-Y_{n_1}\le C B\big(1+\log(2+(n_1-n_0)/P)\big)^K. \tag{1}
   $$
2. For every $X_0\ge0$ one has
   $$
   Y_n\ge B\quad\text{whenever}\quad
   q n\ge P b^{C\sqrt{h\log(2+h)}}. \tag{2}
   $$
   In particular
   $$
   \sup_{n\ge0}(nB-X_n)\le C' B\big(h\log(2+h)\big)^{K/2}. \tag{3}
   $$
3. When $X_0=O(h)$ put $\tau=\min\{n:Y_n\ge B\}$. Then
   $$
   \sqrt{2h/D}-O(\log(2+h))
   \ \le\ \log_b(q\tau/P)
   \ \le\ O\!\left(\sqrt{h\log(2+h)}\right). \tag{4}
   $$
   The lower bound allows dependence on the initial $O(h)$ constant.

In particular $\log_b(q\tau/P)=h^{1/2+o(1)}$. These estimates hold at finite scales. They have no convergence hypothesis on the limiting curves of [DepartureTimes](DepartureTimes.md).

## 1. The coefficient used to count entries

Use $Z_n=-1-Y_n$. At a fixed integer band $j$, possibly negative, with $jB\le Z_n<(j+1)B$ write $v=Z_n-jB$. Then
$$
 X_n=(n-j)B-1-v,\qquad n-j\ge1 .
$$
If $q\mid b$ use the exact rule of DepartureTimes. Otherwise use subadditivity with $X_n+v=(n-j)B-1$, giving
$$
 Z_{n+1}-jB\le F(v)+c-s(t),\qquad
 (c,t)=
 \begin{cases}
 (a,q(n-j-1)),&q\mid b,\\
 (a+q,q(n-j)),&\text{in general}.
 \end{cases} \tag{5}
$$
In the second case we used $s(q(n-j)-1)\ge s(q(n-j))-1$. Within one band $t$ increases by $q$.

Choose a fixed integer $c_0$ such that at every coefficient at most $c_0-1$ the comparison in (5), on arbitrary clocks of stride $q$, has peak $O(H+1)$ from all starts of size at most $H$. This is always possible, without phase restrictions, by the low-coefficient lemma in Section 1 of [CriticalSpeed](CriticalSpeed.md). We may also use phase-specific estimates at $q\mid b$, as explained in Section 5 below. Put
$$
 K=\max(0,c-c_0).
$$
If $c<c_0$ there will be no full band crossing from a fresh entry in the argument below.

A **successful entry** into band $j$ is a step from $Z_{n-1}<jB$ to $Z_n\ge jB$ followed by attainment of $(j+1)B$ without returning below $jB$. Call the clock in (5) at this input $t_j$. The first value of $v$ is at most $H=Dh+q+|a|$, because $Z_n-Z_{n-1}\le H$. By the linear bound of [LinearComparison](LinearComparison.md), any such crossing requires at least $\delta P$ steps from entry, for a fixed $\delta>0$ independent of the index, initial position and band.

## 2. A necessary condition on the actual integer clock

Let $R=b^{\lceil3\log_b h\rceil}$. We prove that for each successful entry there is a nonnegative integer $l$ with
$$
 s(l)\le c-c_0,\qquad
 lR-C_1 h\le t_j<(l+1)R. \tag{6}
$$
The constants are independent of $h$. In particular a whole crossing cannot begin far from a clock whose high digits have bounded sum.

Divide the clocks into intervals $[lR,(l+1)R)$. Call such an interval active when $s(l)\le c-c_0$. Within any other interval the translated coefficient in (5) is $c-s(l)\le c_0-1$. From entry at most $H$ the peak there is at most $C_2 h$ by the choice of $c_0$. During the last $\lceil C_2 h\rceil+2$ updates the local digit cost is at least
$$
 D\log_b R-D\log_b h-O_{b,q,C_2}(1).
$$
Indeed these arguments are below $R$ and within $O_{q,C_2}(h)$ of it. This lower bound exceeds the digit sum up to $C_2h$ plus $|c|+1$ for large $h$. Hence an uninterrupted nonnegative portion starting by those final updates must end before or on the last output. The peak estimate also precludes crossing the whole band inside this interval.

If the entry occurs in an inactive interval, it must therefore be in its last $O(h)$ clock units. It then only decreases up to the next interval and enters there at most at $H$ if it survives. That next interval must be active by the same argument applied to its whole length. This proves (6).

## 3. Counting the bands

For $n_0<n_1$, list the whole bands with $Z_{n_0}<jB$ and $(j+1)B\le Z_{n_1}$. For each take the last entry before the first subsequent attainment of its upper boundary. These are successful entries in increasing order. Each needs at least $\delta P$ steps before the next can begin. The subtraction of $j$ in (5) changes the corresponding clock spacing by only $q$ for consecutive bands. Thus the $t_j$ are separated by at least $q\delta P/2$ for large $h$ and span at most $q(n_1-n_0)$.

With $l$ as in (6) put $u=\lfloor lR/P\rfloor$. Since $R$ divides $P$ for large $h$, $s(u)\le K$. Only a bounded number of the entries correspond to the same $u$ by the spacing and $R=o(P)$. All such integers $u$ lie in an interval of length $O_{b,q}(1+(n_1-n_0)/P)$.

In any interval of length $T\ge1$, the number of nonnegative integers of digit sum at most $K$ is $O_{b,K}((1+\log(2+T))^K)$. Cover by two aligned intervals with length the least power of $b$ exceeding $T$. On each one the suffix is specified by at most $K$ choices of positions with repetition. This proves the number bound for the whole bands. At most two more band widths account for the ends of the range, proving (1).

## 4. Eventual escape in the other direction

Take an integer $l\ge C_3\sqrt{h\log(2+h)}$ for a sufficiently large constant $C_3$, and put $T=P b^l$. By (1) there is an integer
$$
 J=\lceil C_4(1+l)^K\rceil+2
$$
such that $Y_n\ge-JB$ throughout $0\le qn\le bT$, and $Y$ never loses more than $JB$ on any subinterval of this range. It suffices to prove that $Y_n\ge 2JB$ at some time $qn\le T$. It will then be at least $B$ throughout $T\le qn\le bT$.

Suppose the desired value is never reached by that time, so $W_n=Y_n+JB$ belongs to $[0,3JB)$. Write $W_n=vP+u$ with $0\le u<P$ and $0\le v<3Jq$. Then
$$
 X_n=((n-J)q+v)P+u .
$$
The prefix is nonnegative since $X_n\ge0$. Adding $3Jq-v$ to it gives $q(n+2J)$. Subadditivity, and $s(v)=O_{b,q}(\log(2+J))$, show that
$$
 s(X_n)\ge s(W_n)+s(q(n+2J))-C_5\log(2+J).
$$
In particular with $t=T-1-q(n+2J)\ge0$, complementation gives
$$
 W_{n+1}\ge F(W_n)+Dl-O_{b,q,a}(\log(2+J))-s(t) . \tag{7}
$$

Take $p$ least with $b^p\ge3JB$. Then $p=h+O_{b,q,K}(\log(2+l))$. Use the list from [SquareRootReturn](SquareRootReturn.md), with parameters $n_p=p+O(\sqrt{p\log(2+p)})$ and $A_p=O(\sqrt{p\log(2+p)})$. For all large $h$ and the entire range of $l$ under consideration we have
$$
 b^{n_p}\le T/2,\qquad
 Dl-O_{b,q,a}(\log(2+J))\ge A_p,\qquad
 2Jq+1<T/2 .
$$
For example when $l\le h$ the required square root is $O(\sqrt{h\log(2+h)})$, and when $l>h$ it is $O(\sqrt{l\log(2+l)})=o(l)$. Choose $C_3$ first for the former range and increase the threshold for $h$ in the latter.

Thus (7) includes a complete decreasing residue list in $[0,b^{n_p})$, and even its last output occurs by clock $qn=T$ (in the sense $q(n+1)\le T$ on the last update). The crossing theorem forces $W_n\ge b^p$, a contradiction. Consecutive choices of $l$ cover the entire tail and prove (2), with the integer rounding absorbed in the constant. Before the beginning of that tail use (1) with $n_0=0$ to obtain (3).

For the lower bound in (4) suppose $X_0=O(h)$. Choose the nonnegative integer
$$
 l=\left\lfloor\sqrt{2h/D}-C_6\log(2+h)\right\rfloor .
$$
For $qn<P b^l$ and $Y_n\ge0$, subadditivity gives
$$
 Y_{n+1}\le F(Y_n)+Dl-q+1-a-s(P b^l-1-qn). \tag{8}
$$
A fresh nonnegative entry from below has size $O_{b,q,a}(h)$, since there $X_n<nB$ and the digit length is at most $2h+l+O_{b,q}(1)$. Apply (9) of [AnyStride](AnyStride.md) at a floor $O(h)$ including the initial value and all entries. The logarithm to base $b$ of the positive peak through this word is at most
$$
 \frac{D l^2}2+O_{b,q,a}\big((1+l)\log(2+h)\big) .
$$
Taking $C_6$ sufficiently large makes this less than $h$. No hit of $B$ can occur in this range, including the last output. This proves (4). In fact for any fixed $\gamma<\sqrt{2/D}$ the positive peak up to $qn\le P b^{\gamma\sqrt h}$ is $o(P)$. $\square$

## 5. Phase-specific versions

For $q\mid b$, fix the shifted residue of $X_0$ and use the phase sets of [DepartureTimes](DepartureTimes.md) at every integer $j$. Their formula (2) also holds for negative $j$, since 2 is invertible modulo the odd part of $b-1$. In (6) one may use a separate $c_{0,j}$ if the fixed-phase comparison at all coefficients through $c_{0,j}-1$ has uniform linear peak from every floor. Indeed the translation by $lR$ preserves those phase sets for large $h$. For periodic choices of these sets and thresholds one can use
$$
 K=\max(0,a-\max_j c_{0,j})
$$
in (1)–(4). In Section 3 count only bands of one residue class of $j$ modulo the period attaining the **largest** threshold. Their entry clocks have the same spacing bound, and a consecutive list of bands has length at most the period times one plus the number of counted bands. The finite table of Section 4 of DepartureTimes has the required linear estimates, so for its rows one may use $c_{0,j}=a_j$. The definition of the critical coefficient alone does not supply a uniform linear peak at every smaller coefficient.

For instance in base six with $q=1$, $a=4$ and $X_0+d\equiv1,4\bmod5$, the exponent $K=2$ works. A successful entry into an even band requires $s(l)\le2$ in (6), and one into an odd band requires $s(l)\le3$. These are tests on the actual integer clock up to the polynomial window in (6), including when the time horizon grows with $h$.

At $a=2$ on the same phases, no positive even band $j\ge2$ can be crossed from the initial position for large $h$. In fact (6) would require $l=0$ and hence $t_j<R$. The prior crossing of band zero already requires at least $\delta P$ steps, and the entry clock for each successive band increases by at least $q\delta P/2$. More precisely, even a nonnegative excursion into band 2 has height $O(h)$ above its bottom: on late clocks only inactive blocks are available, and the argument of Section 2 bounds the whole excursion. Thus $nP-X_n\le 2P+O(h)$ for all $n$ in this example.

The estimates bound how far a river falls behind a fixed row speed and when it must eventually run ahead. They do not provide simultaneous agreement of the offsets of two different rivers.
