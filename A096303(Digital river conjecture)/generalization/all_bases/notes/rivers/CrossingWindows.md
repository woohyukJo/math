# Windows for one drift reached by almost every other drift

Let $b\ge2$, $D=b-1$, $m$ its odd part, $T_d(x)=x+s_b(x)+d$. Put $l=\operatorname{ord}_m(2)$, with $l=1$ when $m=1$. A phase is $x+d\bmod m$. Take $2/3<\beta<1$ and, for large $J$, put
$$
 T=\lfloor\log_b J\rfloor,\quad t=\lfloor T^\beta\rfloor,\quad
 X=b^{T-14t},\quad K=b^{T-15t}.
$$

**Theorem.** For a single integer $d=J+o(J)$ in any prescribed class modulo $D$, form the sets
$$
 U_\rho=\bigcup_{\substack{1\le k\le K\\l\mid k}}
 \{x: kd-X\le x\le kd,\quad x\equiv\rho\bmod m\}.
$$
They have the following two properties.

1. For each $\rho$, all members of $U_\rho$ meet at drift $d$ at one prescribed point. A member in row $k$ takes $n_*-k$ steps, where the same $n_*$ works for all rows and residues.
2. Outside a set of $O_b(b^{30t})=J^{o(1)}$ exceptional integers $d'\in[J/2,2J]$, every start $0\le x\le Kd/8$ at drift $d'$ visits $U_\rho$ if and only if $x+d'$ and $\rho+d'$ are on the same doubling cycle modulo $m$. The visits in the affirmative statement take at most $K/3$ steps.

The first conclusion concerns $T_d$ and the second $T_{d'}$. One cannot concatenate a path at $d'$ with its continuation at $d$ and claim a meeting at $d'$. Section 4 gives a consequence entirely about ordinary first exits.

A consequence is a **one-switch statement**. At every retained $d'$, for one fixed label and all starts up to $Kd/8$, first iterate $T_{d'}$ and then $T_d$. One may choose a common $\rho$ compatible with the label at $d'$, so these paths all visit the same point. The switching time may depend on the start and the construction need not return to $d'$. In fact, for a short interval of starts in one phase one can impose the same switch time throughout, by the slack in (4). When $d'\equiv d\bmod m$ the two maps use the same label system.

## 1. A longer list of starting clocks

Use [SingleDrift](SingleDrift.md) with any fixed allowed $\delta$. Its proof gives the same conclusion (1) there on **all** the additional windows $kd-X\le x\le kd$, $1\le k\le K$. The present $K$ counts rows and is unrelated to the even exponent in the multiplier construction. In the notation of that proof the assigned signed offset is
$$
 y_k=x-kPZ=x-kd-kC .
$$
It is negative and has magnitude at most $X+KC<b^{T-13t}$. Moreover $kZ<b^{n-1}/2$ and $kZ$ precedes the entire decreasing list used for a negative start in Section 2 of that note, by $\log_b Z\le t+L+3$ and $n>T-6t$. No bound on $s(kZ)$ is needed for this sign. Everything after the first switch is unchanged. Taking $l\mid k$ makes $2^{n_*-k}$ independent of the row modulo $m$. This proves part 1.

## 2. Sampling a rotation

We give a parameterized estimate for the second assertion. Choose integers $W,N$ satisfying
$$
 100\le W\le X,\qquad Q=\lceil 32l d/W\rceil,\qquad
 8Q\le N,\qquad 100lN\le K,\qquad 100lND(2T+5)\le W . \tag{1}
$$
Exclude the drifts $d'$ with
$$
 \|q d'/d\|\le 1/N\quad\text{for some }1\le q\le Q, \tag{2}
$$
where the norm is distance to an integer. There are
$$
 O_b(Qd/N+Q^2) \tag{3}
$$
such integers, by summing $O_b(q)$ intervals of length $2d/(qN)$ for each $q$.

For any retained drift, any interval of $N$ successive indices $u$ and any shift $\theta$, the fractional parts of $\theta+u d'/d$ meet every circle interval of length $W/(4ld)$. Indeed the pigeonhole principle applied to the first $N+1$ multiples gives a coprime numerator and denominator $p,q$ with $1\le q\le N$ and $|qd'/d-p|\le1/N$ after reduction. Thus $q>Q$. After absorbing the initial index into $\theta$, the first $q$ points are within $1/N$ of a translated mesh of spacing $1/q$. The largest gap is at most $1/q+2/N<W/(4ld)$.

Suppose $x+d'$ and $\rho+d'$ have the same label. Fix $r\in[0,l)$ with $2^r(x+d')\equiv\rho+d'\bmod m$. Take $n=r+lu$ with $N\le u<2N$. By the preceding rotation bound there is a choice and a positive multiple $k$ of $l$ such that
$$
 kd-3W/4\ \le x+nd'\le\ kd-W/2 . \tag{4}
$$
We divided the desired interval by $ld$ to apply the bound. Also $k\le K$ by (1) and $x\le Kd/8$. Throughout these steps the true positions at drift $d'$ stay below $b^{2T+5}$ by first crossing, since $x\le Kd/8$, $d'\le2J$, $n\le2lN$ and each digit sum there is at most $D(2T+5)$. Thus the accumulated digit sums are at most $W/50$. This proves the hit, with room on both sides of the window. The converse is the phase rule.

With $W=X$, $N=\lfloor K/(100l)\rfloor$, (1) holds for all large $T$ and (3) is $O_b(b^{29t})$, which suffices for the stated bound. With $W=\lceil J^{1/2+\epsilon}\rceil$ and $N=\lfloor J^{1/2}\rfloor$ for fixed $0<\epsilon<1/2$, (1) also holds and the exceptional count is $O_b(J^{1-\epsilon})$. This version uses much thinner intervals.

## 3. Many rows witnessing a difference

Assume two permitted starts in $[0,Kd/16]$ of one label at a retained $d'$ have different colors. A color may be a meeting class under $T_{d'}$, or any coloring preserved by the updates up to $Kd$. For a finite first exit we include all inputs below that exit boundary. Assume $W,N$ as in (1).

First advance the two starts at most $l$ steps each so they have the same phase. The resulting positions stay below $Kd/8$. Along the progression of spacing $m$ between them, choose a change $x,x+m$. For every $\rho$ with $\rho+d'$ in the same cycle, (4) works simultaneously for these two starts at the same index $n$, since both phases are the same. Indeed the second nominal location changes by just $m$ and its accumulated digit sums obey the same bound. Thus the row interval $[kd-W,kd]$ contains two points of residue $\rho$ with different colors. A chain in that residue in the interval gives a neighboring pair there, of spacing $m$, whose colors differ at $d'$ but which meets at $d$.

More generally, (4) gives a common switch time for all starts of one phase in $[x,x+W/8]$ within the input range, since their nominal offsets differ by at most $W/8$ and each has digit error at most $W/50$.

The argument works separately for each consecutive group of $N$ indices $u$, starting with $u=N$, up to $u<\lfloor K/(16l)\rfloor$, using $r+lu$ for the time. For these times the total digit cost is $O_b(KT)=o(X)$. When $W=X$ this gives $\gg_b K/N$ **distinct** such rows, since the same initial $x$ is used throughout and the nominal locations are strictly increasing with gaps at least $d'>W$. When $W<X$, restrict the upper limit of $u$ further to $\lfloor W/(100 l D(2T+5))\rfloor$ and use the original proof whenever the extended range is empty.

For example with $W=X$ and $N=\lfloor b^{\epsilon T}\rfloor$ for fixed $0<\epsilon<1$, all but $O_b(J^{1-\epsilon} b^{14t}+b^{28t})$ drifts have the implication giving $\gg_b b^{(1-\epsilon)T-15t}$ rows. In particular the number of necessary comparisons can grow almost linearly in $J$ while the fraction of exceptional drifts still tends to zero.

## 4. Comparing finite exits on a common set of inputs

Use the entry interval $[0,d'+Da)$ of [ExitCertificate](ExitCertificate.md) for the first exit at $b^a$. Fix any constant $C>4$ and assume
$$
 3T+5\le a\le C J .
$$
Then $d'+Da<Kd/16$ for large $J$ and $Kd<b^a$. The images of $U_\rho$ at this exit contain **every** exit from the entry interval of the label of $\rho+d'$ for retained $d'$. The orbit reaching the indicated $U_\rho$ does so before its first exit. All members of $U_\rho$ at drift $d$, on the other hand, have the same first exit there, since the meeting of part 1 occurs before $b^a$ by its time bound.

If the conjecture fails on a label at a fixed drift, the exit rank for that label at every such $(d',a)$ is at least two eventually by ExitCertificate. Thus for all but $J^{o(1)}$ drifts the **same fixed collection** of rows chosen at $d$ must show a change of an adjacent pair at $d'$ in each compatible residue. One may restrict the test to a shorter list of rows. For example take $W=X$ and $N=\lceil TQ\rceil$ and the original group $N\le u<2N$ in Section 2. For starts bounded by $O_{b,C}(J)$ the row index in (4) is at most $8lN$ for large $J$, since $d'/d\le2$. These $O_b(Td/X)$ intervals have total length $O_b(J\log J)$, and (3) costs $O_b(J/\log J)$ exceptional drifts. Consequently, if for every label the fraction of drifts with **no** change on these rows in a chosen compatible residue has positive limit superior as $J$ grows, the conjecture follows. The cut exponent may vary in the stated range.

The restriction to complete rows of the chosen width matters. Individual paths at $d'$ have not been shown to hit any one specified point of these intervals. Nor does agreement at the single constructed drift supply the required fraction of other drifts.

The [integer examples](verify_crossing_windows.py) check (2), (4) and actual arrivals for several rotations. They deliberately include excluded drifts, and test only the entrance mechanism with arbitrary grid spacing.
