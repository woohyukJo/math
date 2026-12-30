# Excluding a whole circle of failed fast tests without enumerating labels

**Status.** Uniform hand argument. The arithmetic hypotheses below are necessary in the fixed-base comparison method. It gives an explicit sufficient run length without a cycle-by-cycle arithmetic search. It does not supply the required common exit or the length of that run in every base.

Take $b\ge128$, $D=b-1$, $R=\lceil\log_2 D\rceil$. On any nonzero stable doubling cycle of representatives $0<x<D$ use $L$ for the largest low representative ($2x<D$). Let $\ell=Gu$ be the period, with $G\mid b^\infty$, $(u,b)=1$. Index the $G$ rotation orbits in doubling order. For $x$ in the $i$th orbit put $\gamma(x)=\gamma_i$. Suppose the following hold on the **whole** circle:
$$
 \begin{gathered}
       6\le\gamma_i\le L+2,\qquad \gamma_{i+1}\ge\gamma_i-1,\\
           x\le\gamma(x)\quad\text{or}\quad
                         2x-D+1\ge\gamma(x).                        \tag{1}
 \end{gathered}
$$
The second inequality includes the closing edge. Also require on each orbit one choice $a=\gamma_i$ or $\gamma_i+1$ allowing a zero lead at every preceding representative $x$ of that orbit, in the necessary sense of [BackwardPhases, (2)](BackwardPhases.md) for $J=\lfloor b/2\rfloor-2$.

**Theorem.** These requirements are incompatible. Consequently, if the coefficient, weight and common passage hypotheses of [RadixBand, Section 1](RadixBand.md) hold with $K=\lfloor R/2\rfloor-1$ and
$$
        N\ge\begin{cases}
          \min(G,\lceil4.5R^2+3R\lfloor\log_2(2R)\rfloor+14R\rceil)
                                                     & D\le60R^2,\\
          \min(G,KR-K(K+1)/2+11R)& D>60R^2,
             \end{cases}                                          \tag{2}
$$
then the entire label meets at every drift. There is no individual orbit condition to verify. The same conclusion holds with any hypotheses giving the same run of necessary tests. For $D>60R^2$ this implies the former sufficient length $\min(G,\lceil1.5R^2+22R\rceil)$. At $R=23$ the new bound needs at most 428 tests, including the closing edge when the whole circle is tested.

## 1. A start of a zero run

Read the binary word of $x/D$ around the circle. Constant runs have length less than $R$ and both bits occur. Call the first zero after a one a start. Call a start small if its representative is at most three. For a start $y$ the preceding representative is $(D+y)/2$. Thus for $y>3$ the first alternative in (1) is impossible there, and $\gamma$ there is at most $y+1$. For $y\le3$ the second alternative is impossible, and $\gamma$ there is at least $(D+y)/2$. Every low representative is at most its assigned $\gamma$.

Take a last zero $x$ followed by $d-1$ ones and then start $y$. We have $2\le d\le R$ and
$$
                   y=D-2^{d-1}(D-2x),\qquad
                       y\ge x-d\quad(y>3).                          \tag{3}
$$
The latter follows by walking $d-1$ steps to the representative before $y$ in (1). If $y>3$ begins at least two zeros, $y<D/4$ and
$$
                  x-y>D(1/4-3/2^{d+2})\ge D/16>R ,
$$
a contradiction. Thus all nonsmall starts are isolated zeros. Here $D/16>R$ holds at $D=127$ but needs care at the next jump. For $D\ge129$ it follows first at 129, then by doubling. $D=128$ has no nonzero stable cycle.

## 2. When all zeros are isolated

In this section assume there is no small start. Use $z=D-2x$ at the zeros. For successive values $z,z'$ separated by $d$ steps, (3) gives
$$
                    D+z'=2^d z,\qquad z'\le z+2d .                \tag{4}
$$
Let $s$ be the shortest spacing. Every $z$ has residue $-D$ modulo $2^s$ by its **incoming** edge. This common modulus is the additional constraint in the circular case.

If the spacings are not constant there is a spacing $d>s$ immediately followed by $s$. Write $z,z',z''$ for the three values there. Since $2^s z'=D+z''>D=2^d z-z'$,
$$
  \frac{2^d}{2^s+1} z < z'\le z+2d,\qquad
                      2^s\mid z'-z .
$$
In particular $z'>z$, $2^s\le2d$ and $2^d<(2^s+1)(2d+1)\le(2d+1)^2$. Hence $d\le8$ and $s\le4$. Also
$$
         z'-z>\frac{D}{2^s}\left(1-\frac{2^s+1}{2^d}\right)        \tag{5}
$$
by $z'>D/2^s$. We give the short endpoint calculation.

* For $s=2$, (5) exceeds $2d$ for $d\le5$ already at $d=3$ using $D\ge127$. For $d\ge6$ its value at $d=6$ exceeds 16.
* For $s=3$, $d=8$ violates $2^d<(2^s+1)(2d+1)$. At $5\le d\le7$ (5) exceeds eight, whereas the largest multiple of eight through $2d$ is eight. At $d=4$ we must have $z'=z+8$ and $D=15z'-128$. Since $0<z''=128-7z'$ and $D\ge127$, $z'$ is 17 or 18. At 17 the value $z''$ equals $z$, so the least period divides seven. But $b$ is then a power of two, so $G=1$. With constant $\gamma$ the second bound in (4) improves to $z'\le z+2$, impossible. At 18 the spacing immediately before $d$ must be three, since otherwise $z'-z$ would be divisible by sixteen. Its incoming value $(D+z)/8=19$ has the wrong parity for $D$.
* For $s=4$ necessarily $d=8$ and $z'=z+16$. The inequality $256z<17z'$ forces $z=1$. Then $z'=17$ and $z''=33$. This violates $z^{\prime\prime}-z^\prime\le2s$ in (4).

The spacings are constant. Hence the least binary period has just one zero. [BackwardPhases, Section 3](BackwardPhases.md) rules this out using the preceding occurrences of that zero.

## 3. A small start

Put $w=D-2L$. By (1) at the representative before a small start $y_0$, $w+y_0\le4$. Thus $1\le w\le3$. Follow the last zero $L$ to the next start $y$ after $d$ steps. If $y>3$, put $z=D-2y$. It is an isolated zero by Section 1 and
$$
                    w\le z\le w+2d,\qquad D+z=2^d w .              \tag{6}
$$
In fact $z>w$, since equality would repeat $L$ with only one isolated zero in the least period.

At the start after $y$, use $\tau=D-2y'$ for a nonsmall start $y'$ and $\tau=-y'$ for a small one. Equation (3) gives in both cases
$$
             D+\tau=2^s z,\qquad -3\le\tau\le z+2s ,
$$
where $s$ is the full spacing for a nonsmall start and one less for a small start. We have $s\le d$ since $D+\tau<2D$ and $z\ge w$. Equality $\tau=z$ is impossible as before. If $\tau>z$, then $2^s\mid\tau-z$ gives $2^s\le2s$, so $s\le2$, whereas $4z\le4(3+2R)<D-3$. Therefore $\tau<z$, and
$$
           2^s\le z+3,\qquad
           2^d w\le(w+2d)(w+2d+4)+3 .
$$
This gives $6\le d\le8$ by $D\ge127$ and comparison at $d=9$ followed by doubling. Now $s\le4$ since $z\le19$. If $s\le3$ the stronger inequality $2^d w\le9(w+2d)+3$ holds. At $d=6$ we need $w=3$ and this inequality fails. At $d=7$ we need $w\ge2$ since $z>w$ and $D\ge127$, and the inequality fails. It fails also at $d=8$.

Thus $s=4$ and $z-\tau=16$, so $z=2^{d-4}w-1$. At $d=6$, $w=3$ gives $\tau=-5$. At $d=7$ the only remaining possibility is $w=2$, $z=15$, with incompatible parity. At $d=8$ we need $w=1$, giving $z=15$, $\tau=-1$. Now the cycle contains one and $D=2^8-15$. The first high after one is $2^7$ and the following start is 15. This start has at least two zeros, contradicting Section 1.

## 4. The two possible summands

We have proved that the next start after $L$ is small. Write
$$
           D=2^a w+y,\qquad 1\le w,y\le3,\qquad w+y\le4 .
$$
The last inequality again uses (1) at the representative before this particular $y$. Both $w$ and $y$ have the parity of $D$.

If $w=3,y=1$, beginning at one the first high is $2^{a+1}$ and the next start is $2^a-1$. The two highs preceding these starts are $a+2$ indices apart. Applying (1) forward between them gives $(D+1)/2-(a+2)\le 2^a$, impossible since $a\ge6$.

If $w=1,y=3$, then $a\ge7$. Beginning at three the first high is $3\cdot2^{a-2}$ and the next start is $2^{a-1}-3$ with $z=9$. Its next start is $D-9\cdot2^{a-4}$ since $D/2<9\cdot2^{a-4}<D$. This is nonsmall, with $z'=2^{a-3}-3$. Thus $z'\le9+2(a-3)$ forces $a=7$. At that endpoint the next start after $z'=13$ is $D-13\cdot8=27$, a nonsmall start with at least two zeros, impossible.

The only remaining alternatives have $w=y\in\{1,2\}$. These are the signed-powers cycles excluded by [BackwardPhases, Section 4](BackwardPhases.md). This proves the circular assertion.

## 5. A run shorter than the circle

Suppose $N<G$. Follow one representative by successive doublings through the $N$ tested indices. They are all distinct. Every consecutive string of $R$ bits on the cycle specifies its starting representative since $2^{-R}\le1/D$. As in [BinaryReturns, Section 3](BinaryReturns.md), discard the prefix up to the second start and the suffix after the last start. This costs at most $6R$ positions including the two partial ends. If there are fewer than two starts the same bound suffices for the whole run. Every nonsmall start in the remaining list is isolated by Section 1. There are at most two small starts because they have the parity of $D$ and are distinct.

Here is the local form of the shortest-spacing argument. In a string of successive nonsmall starts, whenever a spacing $d$ is followed by a smaller spacing $s$, the spacing $u$ immediately **before** $d$, if present, must satisfy
$$
                  u<s,\qquad 2^u\le2d .                            \tag{6}
$$
Indeed $2^{\min(u,d)}$ divides $z'-z$ in (4). If $u\ge s$, the calculation in Section 2 applies word for word. Its two endpoints use only distinctness in the string, the preceding spacing and the following edge of (4). In particular a return to the original value two gaps later is impossible here. For $u<s$ the divisibility and $0<z'-z\le2d$ give the second claim.

Remove the peak $d$ of each such decrease from the list of spacings. Decreases cannot be consecutive by (6). The retained spacings are nondecreasing, with a strict increase across any internal deletion. The preceding values $u$ of the deleted peaks, when present, are strictly increasing and lie between 2 and $\lfloor\log_2(2R)\rfloor$. Counting also a possible initial peak, at most $\lfloor\log_2(2R)\rfloor$ spacings are deleted. A string of equal retained spacings $s$ was consecutive in the original word. Its total length is less than $R+s$, since otherwise the $R$ bits at its first two starts would be identical. Summing $R+s$ over $2\le s\le R$, the length between the first and last start of the string of nonsmall starts is less than
$$
                     1.5R^2+R\lfloor\log_2(2R)\rfloor .
$$
There are at most three such strings and the at most four gaps incident to small starts each cost at most $2R$. Including the two ends proves the first bound of (2).

## 6. The preceding spacing shortens the next string

Assume $D>60R^2$. Then $R\ge14$, since $2^{13}<60\cdot13^2$ and $2^R/R^2$ increases here. We prove the sharper second bound of (2) directly on the tested segment when $N<G$. Its representatives are distinct. In particular this argument uses no closing edge.

Begin at the last zero of the first zero run visible in the segment. This loses fewer than $2R$ positions, counting the possible initial ones. Each later nonsmall start is isolated by (3). Up to the first later small start, record the spacings between the successive last zeros. If $z=D-2x$ at the current last zero and $z'$ at the next, the spacing $d$ satisfies
$$
            2\le d\le R,\qquad 2^d z=D+z',\qquad z'\le z+2d .        \tag{7}
$$
The first of these zeros need not be isolated. Its outgoing relation uses only that it is the last zero before the ones.

### No decrease and at most one large spacing

Suppose $d,s$ are consecutive spacings with values $z,z',z''$. Then $z''-z'$ is divisible by $2^{\min(d,s)}$. If $d>s$, (5) and $z'-z\le2d$ give
$$
           2^s>3D/(16R)>45R/4,\qquad
                         z'<2D/2^s<32R/3 .
$$
Thus $-2^s< -z'<z''-z'\le2R<2^s$, forcing $z''=z'$. This contradicts distinctness. The spacings are nondecreasing.

If $d>\lfloor R/2\rfloor$ and a next spacing $s$ exists, $s\ge d$ and $2d\ge R+1$. Hence $z'<2D/2^s\le2^d$, while $2R<2^d$. The same divisibility forces equality again. Therefore at most the final spacing exceeds $\lfloor R/2\rfloor$.

### Cost of all equal spacings

Take a maximal string of $n$ copies of a spacing $d\le\lfloor R/2\rfloor$. Let $c$ be the preceding spacing, or 1 at the beginning. For the values $z_0,\ldots,z_n$ on this string, the first difference $z_1-z_0$ is divisible by $2^c$, by (7) or simply parity. Each subsequent difference is exactly $2^d$ times the preceding one. Thus
$$
        2^{c+(n-1)d}\le |z_n-z_{n-1}|< 2^{R+1-d}.
$$
For the upper bound use $z_{n-1}<2D/2^d$ and $z_n-z_{n-1}\le2d<2^{R+1-d}$. Integrality gives the useful estimate
$$
                            nd\le R-c .                              \tag{8}
$$
There are at most $K$ strings, and their preceding values are strictly increasing from 1. Their total length in positions is at most $KR-K(K+1)/2$. The final possible large spacing costs at most $R$.

### The part beginning with a small start

Every later small start costs at most $2R$ positions from the preceding last zero through the new last zero, since each constant run has length less than $R$. There are at most two such starts by parity and distinctness. A nonsmall start immediately following a small start has $z\le4R+2$. Indeed the high before the small start has coefficient at least $D/2$ and the next such high is at distance at most $2R$ with coefficient at most the new low plus one.

If two successive nonsmall starts follow, their values $z,z'$ are at most $4R+2,6R+2$. There cannot be any further start. Otherwise let $z''$ be its usual value when nonsmall and the negative of its representative when small. In both cases $-3\le z''\le8R+2$, and $D+z''$ is a power of two times $z'$ by (3), using one fewer doubling in the small case. Both $D+z'$ and $D+z''$ are divisible by a common power of two at least
$$
                         \frac{D-3}{6R+2}>8R+2 .
$$
Since $z'>0$ and $z'\le6R+2$, this forces $z''=z'$, impossible in either case.

There are consequently at most three nonsmall starts after the first small one under consideration, each costing at most $R$ positions. Count the last zero itself and the possible suffix of ones by $R$. Including the initial loss, the optional large spacing and the part with small starts, the total segment length is strictly below
$$
            KR-K(K+1)/2+(2+1+4+3+1)R.
$$
A segment without a zero is shorter still. This proves (2). $\square$

The use of $b\ge128$ in the arithmetic above is explicit. The [checks](verify_spacing_bounds.py) concern only endpoint inequalities on spacings. No label or base list is checked. The passage and width hypotheses still concern the dynamics, and improving them remains necessary for a general all-base proof.
