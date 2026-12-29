# Rounding a whole sequence of descent times

**Status.** Hand improvement of the motion bound in [DigitProfile, Section 4](DigitProfile.md). The grid defining the piecewise constant velocity bounds is unchanged. Rounding the clock at the first visits to the grid makes the loss at intermediate cuts telescope.

Keep the notation $b,B,j,z,G_j,M_j$ there. At a new order $j+1$ the time cells in the preceding order have length $1/b$. Within a single time period and an open spatial strip, let
$$
                   z(t)=a+t-y(t)-Q_j .
$$
Use a grid of $d$ cells on $[0,1]$ with a nondecreasing upper bound $M_j$ on downward speed. Define $G_j$ by integrating $1/(1+M_j)$, extended with slope one on negative arguments.

Suppose the following apply.

* Up to first passage of any level $z_1\le1$ from below, $z'\le V$ almost everywhere, with $V\ge1$.
* On each interval of whole preceding-order periods where $z\le u$, $0<u\le1$, the displacement in $y$ is at least $-M_j(u)$ times the duration minus $1/b$. The bound at zero uses zero speed on an interval where $z<0$ in the interior.

The second hypothesis is the whole-period displacement inequality (3) of DigitProfile after rescaling. At the upper endpoint of a cell it follows by comparing to a slightly higher parameter and using the right limit of the velocity. At zero restrict first to the case of strict inequality before first arrival. More explicitly, on a compact interval where $z<0$ its maximum is strictly negative, so the periodic return at $Q_j$ gives the lower comparison. If equality is reached just at the last time, use the comparison with that same periodic solution through all earlier times and continuity. The solution can be translated by an integer to start just below the prescribed height, with loss at most one unit. The same endpoint convention applies by continuity at strip boundaries.

**Lemma.** For every part of the given interval on which $z$ goes from $z_0$ to $z_1\le1$, its duration satisfies
$$
              T\ \ge\ G_j(z_1)-G_j(z_0)-\frac{d+1+2V}{b}.           \tag{1}
$$

If $z_1\le z_0$ the claim is immediate. Otherwise stop at the first attainment of $z_1$. Let $s$ be the first mesh time in $b^{-1}\mathbb Z$ at or after the starting time. If the attainment is no later than $s$, use $z_1-z_0\le V/b$.

Let $u_0$ be the maximum of $z$ from the starting time through $s$. Thus $G_j(u_0)-G_j(z_0)\le V/b$. Insert the intermediate grid boundaries between $u_0$ and $z_1$, including zero if necessary. This gives successive levels $u_0<\cdots<u_n=z_1$ with $n\le d+1$. Take $w_i$ to be the slope of $G_j$ on $[u_{i-1},u_i]$, so $1\ge w_1\ge\cdots\ge w_n>0$.

For $1\le i\le n$ let $\tau_i$ be the first time at $u_i$. Use
$$
      t_0=s,\qquad t_i=\lfloor b\tau_i\rfloor/b\quad(i\ge1),
                       \qquad e_i=u_i-z(t_i)\quad(0\le i\le n).
$$
The rounded times are nondecreasing. Every $e_i$ is nonnegative, and $e_i\le V/b$ for $i\ge1$. The interval $[t_{i-1},t_i]$ stays below its upper level $u_i$ until possibly the last point, so
$$
     w_i\big(z(t_i)-z(t_{i-1})\big)\le t_i-t_{i-1}+1/b .
$$
This also holds for a zero-length interval. For the errors we have
$$
 \sum_{i=1}^n w_i(e_i-e_{i-1})
     =w_n e_n-w_1e_0+\sum_{i=1}^{n-1}(w_i-w_{i+1})e_i
                    \le V/b .
$$
Adding the whole-period inequalities, including the removed initial part, gives (1). No lower speed bound for $z$ is required. $\square$

In both profile regimes of [AlignedEntrance](../rivers/AlignedEntrance.md) one may use $V=10$. Indeed $z\le1$, $Q_j<1.18$ and the remaining clock fractions sum to at most $j\le6$. The input field at argument $x$ is bounded below by $-\max(x,0)$, also for the located velocity there by its geometric bound. It follows that $z'\le 1+1+1.18+6<10$. With $d=129$ the error in (8)–(11) of DigitProfile can therefore be taken to be
$$
               E=150/B\qquad(B\le b).
$$
The same grid previously used $2620/B$ by bounding both fractional end intervals at each cut. In the [checks](../rivers/verify_aligned_entrance.py) the old routine multiplies the argument called `cell_error` by $d+2=131$. Passing the rational number $150/131$ gives the new error exactly.
