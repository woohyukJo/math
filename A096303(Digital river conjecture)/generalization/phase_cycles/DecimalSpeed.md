# A unit upper speed and a delay at coefficient five in decimal

Let $s=s_{10}$, $F(x)=x+s(x)$, $P=10^h$, $Q=P/10$. Use nonnegative portions of
$$
 x'=F(x)+a-s(i),\qquad 3\nmid x-i+a-1. \tag{1}
$$
We prove two statements.

1. At coefficient 4 every record limit from zero satisfies $f(t)\le t$.
2. At coefficient 5 an entry at any nonnegative clock with height at most $6P/1000+o(P)$ cannot reach $9Q$ by clock $2Q+10^{-6}P$ for sufficiently large $h$.

The finite part uses [verify_decimal_speed.py](verify_decimal_speed.py). It includes the two grids of lower bounds, which are checked step by step with exact rational masses. We use the notation of [DecimalWindow](DecimalWindow.md) for records, digit sums of terminating expansions $S$, mass $M$ and the scaled last passage $G(i)=10N g(i/N)$.

## 1. Strengthening the cost

Use the cells of [DecimalPassage](DecimalPassage.md), Section 1, with the same $r=7/8$, $L=\sum_{j=0}^9r^j$, cell size 10000, entry allowance 52 and clock length 100. Use 500 bins of width 20 in place of the wider bins. At fixed effective coefficient and local additive term $k$, take the half-price $r^{5-k}/2$. This amounts to $7^{85-k}8^{75+k}$ after scaling by $2\cdot7^{80}8^{80}$. The same cutoffs apply, checked against the cap at $k=61$.

The function `passage` uses the enlarged upper comparison, fresh choice of phase and coefficient on every word, and free decreases and rounding to a bin end between words, exactly as in DecimalPassage. The normalized cost is now
$$
 D=34128741591694793227997386/33027614159156112483590625 .
$$
The bad-cell fraction $\eta$ of that note is unchanged. A whole skipped cell has factor $\zeta=r^{10000-52-5}/(1-r^{10000})$. Consequently the factor $\gamma=D(1-\eta)/(1+D\zeta L^3)$ exceeds $41/40$ and $\gamma/r>1173/1000$. Reducing the original coefficient by one multiplies every price at fixed local coefficient by $1/r$ and the skipped weight factor by $r$. Thus on any grid the two inequalities from DecimalWindow read
$$
 S(G(i))\le S(i)+a-2,\qquad
 M(G(j))-M(G(i))\ge k_a(M(j)-M(i)) ,
$$
with $k_4=1173/1000$, $k_5=41/40$. Here termination is part of the first assertion. The normalized interval estimate is obtained by the limiting whole-cell argument of DecimalWindow.

## 2. Rules for the grids

A pair $i,v$ records $G(i)\ge v$ and is used only at levels in the domain of $g$. Each item $j,w$ in a grid advances the bound from the preceding pair. There are two types.

* The letter m denotes a mass comparison. Let $d=S(j)+a-2$ and take the largest integer $z<w$ with $s(z)\le d$. Write $d-s(z)=9b+u$ with $0\le u<9$. The greatest mass at a terminating argument below $w$ with the allowed digit sum is
$$
 M(z)+r^{s(z)}\big(1-(r^9/L)^b(1-M(u)/L)\big).
$$
Indeed the largest argument fills $b$ nines immediately after the decimal point, then uses the digit $u$. Each fractional prefix digit 9 multiplies the remaining mass by $r^9/L$. The verifier checks that $M(v)+k_a(M(j)-M(i))$ exceeds this mass.
* The letter s denotes translation. Subtraction of $i/N$ from position and $v/(10N)$ from clock gives coefficient $c=a+s(i)-s(v)$ until the first carry. At $c<a$ the verifier requires $w-v\le10(j-i)$, using unit upper speed from zero. At $c=a=4$ the permitted increment is $w-v\le3(j-i)$ with $j-i$ a power of ten, using the preliminary bound in Section 3 below. In the latter case the position must admit a small extension past $j$. In both cases all prefix additions are checked on the input intervals.

The justification for translation is as in DecimalWindow. If the next bound failed, an uninterrupted portion after the translated clock origin would start with excess $o(P)$ and traverse the indicated position interval before the clock cut. One stops just short of the upper position edge for unit speed or slightly beyond it for the preliminary last passage bound. In the second case one rescales by $(j-i)/N$. The digit identities remain exact and preserve unit membership. A contrary record limit would violate the respective estimate.

## 3. Starting the rules

Below coefficient 2 the linear peak of [UnitForward](UnitForward.md) excludes any positive limiting rise from zero. At coefficient 2 the digit budget at level 1 gives $S(g(1))\le1$ for any limit from zero exceeding 1. By the mass inequality, valid with at least the coefficient-four factor, $M(10g(1))>1$. Thus $g(1)\ge1$. The grid extension in DecimalWindow, Section 2, gives unit upper speed. That note proves the coefficient-three bound as well.

At coefficient 4 a preliminary estimate holds for every limit from zero exceeding 1:
$$
 10g(1)\ge3.
$$
On grid $N=100$ use $G(46)\ge200$ from the last chain in DecimalWindow, which uses only lower coefficients for its speed steps. The digit budget at 100 is 3, so an image below 300 would be at most 210. This is impossible since $1.13(M(100)-M(46))>M(210)-M(200)$. This proves the preliminary rule without assuming unit speed at coefficient 4.

## 4. The conclusions

Use $N=1000$. The two lists in the verifier specify all intermediate bounds, with initial and final pairs as follows.

| List | Initial | Final | Number of advances |
|---|---|---|---:|
| `GRID4` | $(0,0)$ | $(733,3001)$ | 49 |
| `GRID5` | $(6,0)$ | $(460,2000)$ | 26 |

For coefficient 4 consider a limit from zero exceeding 1. The first list is justified by Section 3. It gives $10g(1)>3$. Since $S(g(1))\le3$, $g(1)$ cannot be below 1. Extending over arbitrary terminating grid intervals as in DecimalWindow proves unit upper speed for coefficient 4.

For coefficient 5 take a limit starting at most at $6/1000$ and exceeding $461/1000$. The second list can now use the coefficient-four speed. At the last pair the mass gain to the next position unit is at least $k_5 r^{s(460)}>r^{s(2000)}/L^2$. Thus $G(461)>2000+1/100$, or $g(461/1000)>0.2+10^{-6}$. By compactness, attaining $9Q$ by the stated cut along an unbounded sequence of exponents would give a limit reaching $0.9$ by that time. This contradicts the last passage bound for the smaller level. $\square$
