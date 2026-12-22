# A speed bound in every base and a count of row repetitions

Fix $b\ge2$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. Write $\log_b^*$ for the iterated logarithm with threshold 1, as in [SparseBoundary](../rivers/SparseBoundary.md). All constants below may depend on $b$, the fixed positive integer stride $q$ and the fixed coefficient $a$. There is no restriction on phases. Throughout the comparison argument the initial clock $t_0$ can be any nonnegative integer.

**Theorem.** For $t_i=t_0+qi$ consider successive nonnegative values
$$
 x_{i+1}\le F(x_i)+a-s(t_i)
$$
starting at $x_0\le H$. Allow fresh starts of size at most $H$ anywhere. In $n\ge1$ steps,
$$
 \max_{0\le i\le n} x_i
 \le C_{b,q,a}\big(H+n(1+\log_b^* n)\big). \tag{1}
$$
Thus the upper estimate in Section 1 of [ClockRates](ClockRates.md) can be made nearly linear even without the bounded test at the preceding coefficient. The starting clock does not enter the bound.

In a block of $P=b^h$ clock units, starting a negative-chart comparison at height $O(h)$, an exit through $P$ therefore takes $\gg P/(1+\log_b^*h)$ steps. Below we count all the repeated rows in a physical block by a single use of (1).

## 1. A sparse ceiling

For $G(v)=\max_{0\le x\le v}F(x)$ write $M_j$ for the largest $v$ with $G(v)-v\le j$ and let $J_0(H)$ be the least $j$ such that $M_j\ge H$. We use the elementary extremal recurrence in Section 1 of SparseBoundary. No density estimate is involved.

For every integer $H\ge2$ there exists $Y$ with
$$
 H\le Y<(b+1)H,\qquad G(Y)\le Y+J_0(H),\qquad
 J_0(H)=\log_b^* H+O_b(1). \tag{2}
$$
Indeed put $j=J_0(H)$, $r=\lceil\log_b H\rceil$. If $M_j<(b+1)H$, use $M_j$. Otherwise $M_{j-1}<H$, and $M_j=M_{j-1}+b^{n_j}$ implies $n_j\ge r$. Set $Y=b^r+M_{j-1}$. The extremal recurrence gives $Dr\le M_{j-1}+j+1$. The maximum from below $b^r$ is $b^r+Dr-1$ and that on the remaining part is $b^r+1+G(M_{j-1})$. Both are at most $Y+j$, as required.

## 2. A line of slope a power of the base

Let $T\ge2$ be an upper bound for the clock. Use a nonnegative integer $u$ and put $V=b^u$. Suppose that
$$
 Y\ge H,\qquad
 Y\ge D(1+u+\lceil\log_b T\rceil)+|a|,\qquad
 qV\ge a+G(Y)-Y . \tag{3}
$$
Then the line
$$
 x_i\le Vt_i+Y \tag{4}
$$
is preserved. If $x_i=Vt_i+z$ with $0\le z\le Y$, we have
$$
 x_{i+1}\le Vt_i+F(z)+a
 \le Vt_i+G(Y)+a\le Vt_{i+1}+Y,
$$
since $s(Vt_i)=s(t_i)$ and digit sums are subadditive. If $x_i<Vt_i$ then the entire digit sum of $x_i$ is at most $D(1+u+\lceil\log_b T\rceil)$, which suffices. Restarts also satisfy (4).

To prove (1) first reset the clock. Take the least power $Q$ of $b$ at least $qn+1$, and write $t_0=lQ+r$ with $0\le r<Q$. For $t_i'=r+qi<2Q$ we have $s(t_i)\ge s(t_i')$. Below $Q$ this follows by concatenation. At or above $Q$, the prefix $l+1$ has weight at least one, the weight of the corresponding prefix 1 for the new clock. Thus (4) may be applied with $t_i'$ in place of $t_i$ and $T=2Q=O_{b,q}(n)$.

We can first assume $H\le n^2$, enlarging constants for small $n$. Choose $Y$ by (2) with argument
$$
 H_1=\lceil\max(H,\,2D(2+\lceil\log_b T\rceil)+2|a|)\rceil
$$
and $V$ the least power of $b$ with $qV\ge a+J_0(H_1)$. Then $V=O_{b,q,a}(1+\log_b^*n)$, so $u\le\lceil\log_b T\rceil$ for large $n$. This gives (3) and $Y=O_{b,q,a}(H+\log(2n))$. Consequently (4) proves (1).

If $H>n^2$, the peak is at most $2H$ for large $H$: up to first crossing every gain is $O_{b,a}(1+\log H)$ and $n<\sqrt H$. Bounded $H,n$ can be included by increasing the constant. This completes the proof. $\square$

The dependence on $J_0$ is forced for a line required to preserve **every** value below it already at clock zero. At that clock the preservation condition is exactly $qV\ge a+G(Y)-Y$. This observation gives no lower bound on the growth of any particular trajectory.

## 3. The physical interpretation

Fix any positive integer $q$, not necessarily a divisor of $b$. Put
$$
 P=b^h,\qquad B=qP,\qquad d=B-Dh-c,\qquad X_{n+1}=F(X_n)+d
$$
with $c$ a fixed integer and $h$ sufficiently large. Take $0\le X_0\le B+O(h)$ and $0\le n\le A P$ for a fixed $A>0$. Then
$$
 -O\big(P(1+\log_b^* h)\big)\ \le\ X_n-nB\ \le\ B+o(P). \tag{5}
$$
If $X_0=O(h)$, the upper bound is $O(h)$. Constants can also depend on the initial bound and on $A$.

For the lower bound put $z_n=(n+1)B-1-X_n$. At every nonnegative input $z_n$, digit subadditivity gives
$$
 s(X_n)+s(z_n)\ge s((n+1)B-1)
 =Dh+s(q(n+1)-1)\ge Dh+s(q(n+1))-1 .
$$
It follows that
$$
 z_{n+1}\le F(z_n)+c+1-s(q(n+1)).
$$
Every fresh nonnegative entry from below is at most $Dh+|c|$. We may take floor $B+Dh+|c|$ including the first input. Apply (1) to the whole clock with restarts to obtain the lower bound in (5). Here $\log_b^* (AP)=\log_b^*h+O_b(1)$ for large $h$ at fixed $A$. For $q\mid b$ one can also use $s(q(n+1)-1)=s(qn)+q-1$.

For the upper bound, let $y_n=X_n-nB$. At a nonnegative input,
$$
 y_{n+1}\le F(y_n)+s(qn)-Dh-c
           = F(y_n)+Dk-c-s(b^{h+k}-1-qn)
$$
for any fixed $k$ with $b^k>qA+1$. All fresh entries from below are $O(h)$ since $X_n=O(P^2)$ on this time range by the elementary digit bound and induction. The unrestricted reverse estimate in [AnyStride](AnyStride.md) gives the asserted upper bounds.

### Repetitions and skips

In the signed chart write $X_n=iB+y$ with $-B\le y<B$. Start at $i=0$ or 1 with $0\le y<B$ using ordinary division. Tentatively increase $i$ by one. If the new coordinate is below $-B$, repeat the old row instead. If it is at least $B$, skip one row. Each adjustment suffices since $X_{n+1}-X_n=B+O(h)$. In particular the adjusted coordinate is $O(h)$ in magnitude.

There can be at most one skip. Indeed every nonnegative portion after a skip, a repetition or a return from below starts with $y=O(h)$, and within it the same reverse inequality as above applies with the advancing row $i$ in place of $n$. Increase the fixed $k$ if necessary since $i\le 2AP+1$. Thus no such portion can reach $B$ by the reverse bound and first crossing. Only the original nonnegative portion can skip.

If $r$ repetitions and $u$ skips have occurred, the assigned row is $i=i_0+n-r+u$. Consequently (5), $|y|\le B$ and $u\le1$ give
$$
 r=O_{b,q,c,A}(1+\log_b^* h) . \tag{6}
$$
This is a bound on the count itself. The argument does not require uniform spacing between successive repetitions.

When $q\mid b$, the negative coordinate $v=-1-y$ on a negative portion has the ordinary comparison coefficient $c-(q-1)$ with increasing clock $q(i-1)$. It is started at height $O(h)$ after a sign change or repeat. Equation (1) then shows that a full crossing through $B$ from such an entry must take at least a constant times $P/(1+\log_b^* h)$ steps. This also gives (6) in those cases.

Neither (5) nor (6) bounds the count by a constant independent of $h$. To distinguish two phases one still needs information on the difference between their counts.
