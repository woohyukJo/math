# An integer schedule and its converse

A full leading clock period has $b$ subperiods. To normalize an upper estimate we will count the number of complete subperiods **before** a crossing. In a constructive schedule we use a whole number of subperiods **including** the crossing. The distinction changes the second term in the scale of the passage law. This note separates the integer calculation from the applications to digit sums in [SharpPassage](SharpPassage.md).

Write $H_0=0$, $H_i=\sum_{l=1}^i 1/l$, and let $\gamma$ be Euler's constant. Use
$$
 \Phi(x)=1\quad(0\le x\le1),\qquad
 \Phi(x)=\frac{1+H_i-x}{i}\quad(H_i\le x\le H_{i+1},\ i\ge1),
 \qquad R_t(x)=t\Phi(x/t).
$$
Set
$$
                   \mathcal W(t)=t(\log t+2\gamma-1).
$$
The two appearances of $\gamma$ will come from the intervals at opposite ends of an integer array.

## 1. A constructive schedule

Fix an integer $J\ge2$. Set $Y_J=J$ and $k(x)=0$ for integers $0\le x<J$. In order $j=J,J-1,\ldots,1$ put
$$
 \begin{split}
   w_j&=\max(1,k(Y_j-1)),\qquad Y_{j-1}=Y_j+w_j,\\
   M(x)&=j,\qquad k(x)=1+k(x-j)
                        \qquad(Y_j\le x<Y_{j-1}).
 \end{split}                                                       \tag{1}
$$
Fill each interval in increasing order. The argument $x-j$ is nonnegative and already defined. Extend $M$ by zero at and beyond $Y_0$.

**Proposition 1.** Uniformly for $J\le d<Y_0$ one has
$$
 \begin{gathered}
     Y_0=\mathcal W(J)+O(\sqrt J\log J),\qquad
                         1\le k(d)\le J+1 ,                          \tag{2}\\
    M(d+k(d-v))\le M(d)-1
       \qquad(v=0,\text{ or }v=1\text{ with }d>J).                  \tag{3}
 \end{gathered}
$$
For $J\le d\le J(\log J)/4$,
$$
                     M(d)=R_J(d)+O(J^{1/3}).                       \tag{4}
$$
In particular the error in (4) can be used uniformly while $d/J$ grows slowly.

To interpret (3), begin at $z=d-v$ and repeatedly spend $M(z)+1$ units of time while gaining one spatial unit. The parameter after a step becomes $z-M(z)$. Stop at $z<J$. Exactly $k(d-v)$ steps occur. The remaining parameter is nonnegative. One further spatial completion at the end of the period cancels the unit cost of the time prefix. Thus the new parameter $d$ in (3) is the old one plus $k(d-v)$.

### Proof

The sequence $k$ is nondecreasing with increments at most one. At the first step it increases to one. Afterwards the argument $x-M(x)$ increases strictly and is at most $x-1$. This gives both claims by induction. Consequently (3) follows from the width $w_j$ of the interval containing $d$, including its first interval of length one.

Let $X_i$ be the first position with $k(X_i)=i$, for all attained positive $i$, and set $X_0=0$. Put $m_i=M(X_i)$. At $X_i$ the argument $x-M(x)$ first reaches or passes $X_{i-1}$. Therefore
$$
           X_i-X_{i-1}=m_i+e_i,\qquad e_i\in\{0,1\}.
$$
At $i=1$ the error is zero. Else it can be one only at a decrease of $M$. Write $E_i=\sum_{l=1}^i e_l$. For $J\le x<Y_0$, $i=k(x)$, $j=M(x)$, the following identity is exact:
$$
                 \boxed{\qquad ij=J+1+X_i-Y_{j-1}-E_i .\qquad}      \tag{5}
$$
Indeed $X_i-E_i=\sum_{l\le i} M(X_l)$. In this sum every summand contributes at least $j$. For $t=j,\ldots,J-1$ the number of extra contributions at height $t+1$ is $\#\{l:X_l<Y_t\}=k(Y_t-1)=w_t$ since $Y_t\le x$. These widths sum to $Y_{j-1}-J-1$, proving (5).

In particular $ij\le J$, so $k(x)\le J$. At $x=X_i$ the distance to the right boundary $Y_{m_i-1}$ is at most $i$ by the width formula, and $E_i\le i$. Thus
$$
              J/i-2\le m_i\le J/i,\qquad X_i=JH_i+O(i).             \tag{6}
$$
Every $E_i$ is $O(\sqrt J)$: there are at most $\lceil\sqrt J\rceil$ terms up to that index, and thereafter a nonzero term requires a drop among the remaining at most $\sqrt J$ values of $M$ by (5).

At $x=Y_j-1$ for $1\le j<J$ use $M(x)=j+1$, $k(x)=w_j$. The distance $Y_j-X_{w_j}$ is at most $j+1$: with $i=w_j$, the recurrence at $x$ gives $k(x-j-1)=i-1$, hence $x-j-1<X_i$. Formula (5) now gives
$$
                     w_j=\frac{J}{j+1}
                                 +O\left(1+\frac{\sqrt J}{j+1}\right).  \tag{7}
$$
The last value $k(Y_0-1)$ exceeds $\lfloor\sqrt J\rfloor$ for large $J$ by (7) at $j=1$. Take $i=\lfloor\sqrt J\rfloor$ and $j=m_i=J/i+O(1)$. Then $Y_j=X_i+O(i)$ by (1). Equations (6) and (7) give
$$
        Y_0=Y_j+\sum_{t=1}^j w_t
            =J(H_i+H_{j+1}-1)+O(\sqrt J\log J).
$$
Since $i(j+1)=J+O(\sqrt J)$ this proves (2). The term $-1$ is the missing first summand in the second harmonic number.

Finally $i=k(d)$ in (4) is at most $J^{1/3}$ for large $J$ by (6). We have $M(d)\in[m_{i+1},m_i]$ between $X_i$ and $X_{i+1}$. To estimate the interior without the potentially large difference between these two values, observe that $w_t=i$ whenever $X_i<Y_t\le X_{i+1}$. Thus
$$
                    M(d)=m_i-(d-X_i)/i+O(1)
$$
on that interval, allowing a partial first and last interval of constancy, each of length at most $i+1$. By (6) and the Lipschitz bound for $R_J$, moving the knots $JH_i,JH_{i+1}$ by $O(i+1)$ costs $O(i+1)$ in the value. This proves (4). $\square$

## 2. A converse for a decreasing table

The second argument does not assume (1). Let $b\to\infty$, $L=\log b$, $1/2\le\beta\le 2/3$ and put
$$
         K=\beta b/L,\quad D_*=\lfloor 2\beta b/3\rfloor,\quad
                     W=(1+o(1))\beta b
$$
with $W$ integral. Take a nonincreasing positive integer function $r(d)$ on $0\le d<W$. Define
$$
    k(d)=\begin{cases}
              0,&d<r(d),\\
              1+k(d-r(d)),&d\ge r(d).
          \end{cases}                                               \tag{8}
$$
Define $F(d)$ as the number of steps $d\gets d+k(d)$ needed to reach $W$ or more, capped at $\lfloor b/10\rfloor$. Take the cap also if progress stops. Set $F(d)=0$ for $d\ge W$. The function $k$ is nondecreasing and increases by at most one, by the same proof as for (1). Hence $F$ is nonincreasing.

**Proposition 2.** Assume
$$
 r(d)\ge F(d)\quad(0\le d<W),\qquad
         F(d)\ge R_{0.80K}(d)\quad(0\le d\le D_*).                   \tag{9}
$$
Let $T$ be the large positive solution of $\mathcal W(T)=W$. Then for an absolute constant $C_0$,
$$
                  F(d)\ge R_{T-C_0b^{0.91}}(d)
                             \qquad(0\le d\le D_*).                \tag{10}
$$
The decimal powers used here leave slack. They are immaterial to the two leading terms.

### Proof

For each fixed $d$, $R_t(d)$ is continuous strictly increasing from zero to infinity as $t$ ranges over the positive reals. This follows on every linear piece, including the initial constant part in $d$. Let $t$ be the greatest parameter with $F(d)\ge R_t(d)$ on all the integers through $D_*$. Thus $t\ge0.80K$ and equality holds at one $d_0$. If $t>1.10K$ we are done since $T/K\to1$. Otherwise let $s$ satisfy $t H_s\le D_*<tH_{s+1}$. Uniformly,
$$
                    b^{0.60}\le s\le b^{0.85}.
$$

For $0\le d\le D_*$ with $tH_i\le d<tH_{i+1}$ we have $k(d)\le i$. Indeed successive subtractions in (8) decrease the current argument by at least $R_t$ there, by (9) and the definition of $t$. The increasing map $x\mapsto x-R_t(x)$ takes $tH_i$ to $tH_{i-1}$ for $i\ge1$, and is negative below $t$. Consequently
$$
                      R_t(d+k(d))\ge R_t(d)-1                       \tag{11}
$$
by the slope $-1/i$ and convexity on $[t,\infty)$. Below $t$ the step vanishes.

Starting at $d_0$, follow the forward steps defining $F$. The cap is inactive since $F(d_0)=R_t(d_0)\le1.10K$. At each step from a point at most $D_*$ the value of $F$ decreases by one, and (11) keeps $F\le R_t$ along these points. In particular at the last point at most $D_*$ the discrepancy to $R_t(D_*)$ is at most one, by (11) and monotonicity of $R_t$. Hence
$$
                 J'=F(D_*)\le t/s+1,\qquad k(D_*)\le s.            \tag{12}
$$

For $0\le j\le J'$ let $Y_j$ be the least $d\ge D_*$ with $F(d)\le j$. Thus $Y_{J'}=D_*$ and $Y_0=W$. Put $q_j=k(Y_j)$, extending $k$ constantly through $W$ if needed. For $1\le j\le J'$,
$$
       Y_{j-1}-Y_j\le q_j,\qquad
                   q_{j-1}\le(1+1/j)q_j+2 .                         \tag{13}
$$
For the first inequality take one forward step at $Y_j$ if the interval is nonempty. For the second, $r(d)\ge F(d)=j$ on $[Y_j,Y_{j-1})$. Starting at $Y_{j-1}-1$, at most $\lceil(Y_{j-1}-Y_j)/j\rceil$ subtractions in (8) can be made before leaving this interval. At the right endpoint $k$ increases by at most one. These estimates also allow empty intervals.

Multiplication of (13) by $j$ and summation gives
$$
           (j+1)q_j\le(J'+1)s+J'(J'+1)
                         \le t+O(b^{0.85}) ,
$$
since $J'\le t/s+1$ and $s\ge b^{0.60}$. Summing the widths and using $D_*<tH_{s+1}$,
$$
 \begin{split}
       W&\le tH_{s+1}+(t+O(b^{0.85}))(H_{\lfloor t/s\rfloor+2}-1)\\
        &\le \mathcal W(t)+O(b^{0.85}\log b).
 \end{split}
$$
This gives $t\ge T-O(b^{0.91})$ by monotonicity and the derivative of $\mathcal W$ on this range. It proves (10). $\square$

The [checks](verify_integer_periods.py) enumerate both interval arrays, the exact identity (5), the restart condition (3) and the threshold inequalities in (13).
