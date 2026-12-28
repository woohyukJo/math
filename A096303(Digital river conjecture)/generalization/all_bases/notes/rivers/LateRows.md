# Using a fixed fraction of the rows before the observed crossing

Fix any $b\ge2$, put $D=b-1$, and keep $P=b^r,Z,k=\lceil\log_b Z\rceil$, $B,C,d=PZ-C$, $H,M,J$ of [FirstExcursion](FirstExcursion.md). Thus $C=Dr-B$, $k\le r^{1/3}$, $J+1\le B\le r^{1/3}$ and $J=\log_b^*r+O_b(1)$ is the ceiling cost at $H=100D(r+2)$. We weaken the condition on $u$ to
$$
             r/2\le u<r,\qquad D(r-u)\ge Dk+J+3D.
$$
Use $R=b^u$, $X=R/b^6$ and $A(r)=\sqrt{r\log\log(10+r)}$.

**Theorem (hand proof).** For every sufficiently large $r$ we can take one $\nu$ with
$$
             r+3\gamma_b\sqrt r\le\nu\le r+C_b A(r)
$$
for fixed positive constants. Set $S=P b^\nu$ and $I_a=\lceil(b^\nu-a)/Z\rceil$. At the ordinary drift $d$ consider all starting integers
$$
         x=PL+y\ge0,\qquad L=a+iZ,\qquad 0\le a<Z,\quad i\ge0 ,
$$
in the following ranges, simultaneously:
$$
 \begin{array}{ll}
 0\le y\le X, &0\le L<b^\nu,\\[2pt]
 -X b^{2-q}\le y<0,&
    1\le L\le b^\nu-b^{\nu+1-q}-Z,\qquad
          2\le q\le u-6-\lceil 3\log_b r\rceil .
 \end{array}                                                       \tag{1}
$$
The first position at least $S$ is reached after exactly $I_a-i$ updates, with offset
$$
 \boxed{\quad (a+I_aZ-b^\nu)P+v,\qquad 0\le v<R .\quad}              \tag{2}
$$
In particular for $q=2$ the symmetric window is available on a fraction $1-1/b-o(1)$ of all rows on every track. In FirstExcursion the number of allowed rows exceeded $P$ by a growing factor, but the fraction of rows through the final cut was not bounded below.

The right-hand interval now extends to every row in the block. The width in (1) for fixed $Z$ can be $P b^{-O_b(1+\log_b^*r)}$ uniformly in the full range of $B$. Only the first observation is used here.

## 1. An envelope above a higher floor

In Section 2 of FirstExcursion use the floor $X$ instead of $M$ in **both** places:
$$
          U_0=X,\qquad U_{i+1}=\max(X,G(U_i)+s(a+iZ)-C),
          \qquad G(u')=\max_{0\le l\le u'}(l+s(l)).
$$
Again take $N$ least such that $U$ attains $R$ or more on some track with input prefixes below $b^N$, then $\nu=N-1$. Its upper bound is unchanged by monotonicity. For the lower bound take the excess above $X$, which has digit sum one. When the chosen maximizing input is below $X$, that step gives excess less than $M$ by the digit bound. Otherwise subadditivity gives the reverse upper comparison at one additional unit. Thus at the smaller test order in FirstExcursion the excess stays below $b^{r/3}=o(X)$, giving the same lower bound.

All nonnegative runs from the permitted positive entries are now bounded strictly by $R$ through $I_a$. In fact $U_i\ge X$ at **each** initial row. All returns from below zero also fit by their one-step bound. A negative run from a sign change has depth at most $M-1$ by FirstExcursion, Section 1. On the last $r^2$ rows of a track the digit weights $s(L)$ and $s(L-1)$ both exceed $C$. No negative run can start there, and one entering this final interval at depth below $M$ ends inside it. This proves nonnegativity at $I_a$ for the positive entries, including those which only start in the last few rows.

## 2. Choosing how late to copy

It remains to force a switch from an initially negative displacement in the second line of (1). Fix $q$ in that range. Put
$$
       E_q=b^{u-q-2},\qquad X_q=E_q/b^2=X b^{2-q},\qquad
                              V=b^{N-q}.
$$
In particular $M=o(X_q)$ uniformly. The excess argument at $X_q$ of FirstExcursion, Section 1, bounds the negative depth by $X_q+M$. Therefore $v=E_q+y$ is strictly between $0$ and $E_q$ while the original negative run persists. On input $L'$ its rule is
$$
               v'=F(v)+D(r-u+q+2)+s(L'-1)-C .
$$

Split the witnessing run up to its first attainment of $R$ by the **first $q$ digits** of the $N$-place input prefix. One interval has net gain at least
$$
                     (R-X)/b^q>3E_q.
$$
Write its prefixes as $w V+t$, $0\le t<V$. Take $A$ the least multiple of $E_q$ at or above the first height on this interval. Thus $s(A)\le D(q+2)$ since $A\le R$. The extraction in FirstExcursion, Section 4, gives a nonnegative path $p$ on a suffix with
$$
        p'\le F(p)+s(A)+s(w)+s(t)-C,\qquad
                   p_{\rm first}\le H,\quad p_{\rm end}\ge2E_q .
$$
Indeed the new floor $X$ is still at most $A$, and every chosen input before the final output is below $R$. The extracted initial height is bounded by a single crossing gain, independently of the floor size.

Place the suffix at the **last** possible interval of this length, rounding down by $\lambda$ to fit the track:
$$
      L'=(b^{q-1}-1)V+t-\lambda,\qquad
            0\le\lambda<Z,\qquad L'\equiv a\pmod Z .
$$
One $\lambda$ works throughout. These inputs are at least $b^\nu-V-Z+1$ and below $b^\nu$, so every allowed start precedes them. Subadditivity on $L'-1$ and $\lambda+1$ gives
$$
             s(L'-1)\ge D(q-1)+s(t)-D(k+1).
$$
This choice of the highest available prefix pays for all but one digit of $s(w)\le Dq$. The advantage of $v$ over $p$ in the terms after $F$ is at least
$$
   D(r-u+q+2)+D(q-1)-D(k+1)-D(q+2)-Dq
                     = D(r-u-k-2)\ge J .
$$
As in FirstExcursion the gap $p-v$ is at most $M$ throughout, forcing a switch by the last copied output. Even when this happens within the last $r^2$ steps, the resulting displacement stays nonnegative there. Any earlier switch is covered by Section 1. Hence all the final displacements are in $[0,R)$. Before $I_a$ the centers are at most $S-P$ and the displacements are less than $P$. This proves the first-crossing assertion. $\square$

## 3. Exact meetings

Both applications in [TwoSidedRows](TwoSidedRows.md) now hold with (1), using the $\nu$ selected here. In Section 1 there take $u=T-14t$ and in Section 2 use the relaxed condition of this note. The formulas for the meeting times and the corrected phases are unchanged, since only the first crossing and the bound (2) are needed in either proof. In the first application this gives exact same-track meetings from a fixed fraction of the rows up to $n_{a,C}$: the additional time is $O(J_{\rm size})$ where $J_{\rm size}$ denotes the requested drift size in that note, and $J_{\rm size}=o(I_a)$ uniformly there. In the second application the first-block origin is unchanged in form and the allowance for $L$ is now a fraction of the whole block.

The interval on the negative side in (1) narrows near the end, and no assumption is justified that an arbitrary approaching orbit visits one of the intervals. The [checks](verify_late_rows.py) test the copied prefixes with late starts, the net digit advantage and the row counts.
