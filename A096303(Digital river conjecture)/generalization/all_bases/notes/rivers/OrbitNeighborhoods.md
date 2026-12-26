# Simultaneous stable neighborhoods on specified rivers

Fix $b\ge2$, $D=b-1$, $m$ its odd part, $s=s_b$ and $T_e(x)=x+s(x)+e$ at a fixed nonnegative integer $e$. Use permitted starts, meaning nonnegative integers with $x+e>0$. A phase means the residue of $x+e$ modulo $m$.

[SimultaneousIntervals](SimultaneousIntervals.md) chooses a drift for several sets of given inputs. We transfer that conclusion to a fixed external drift, at locations which the original orbits are **forced** to visit. The same location works for any given bounded number of trajectories. The placement may vary with the trajectories, but the list of possible locations is chosen without knowing which entrances the original orbits use.

## 1. Result

Fix the number $k\ge1$ of starts, and put $H=2+e+D\lceil\log_b(M+2)\rceil$. Choose an integer $L$ and other parameters by
$$
 (\log_b H)^3\le L\le H^{1/2},\quad
 A=\lfloor\log_b L\rfloor,\quad n=\lfloor A^\eta\rfloor,\quad
 t=\lfloor n/3\rfloor,\quad R=\lfloor D\eta n\log_b A\rfloor ,
$$
where $\eta>0$ is sufficiently small in terms of $b,k$ as in SimultaneousIntervals. Take $H$ sufficiently large. There is a list of disjoint consecutive blocks in
$$
 \big(M,\ M+b^{L^{1+o(1)}\log H}\big) \tag{1}
$$
with the following property. For **every** $k$-tuple of starts at most $M$, at some one block in the list take each orbit at its first visit $z$ to the block and write $z_i=T_e^i(z)$. The following holds separately for every one of these $k$ entrances, in this same block.

For arbitrary errors $\epsilon_1,\ldots,\epsilon_t\in\mathbb Z$ with $\sum|\epsilon_i|\le R$, start at $Z_0=z$ and take
$$
 Z_i=T_e(Z_{i-1})+\epsilon_i\quad(1\le i\le n),\qquad
 \epsilon_i=0\quad(i>t).
$$
All the positions remain inside the block. The value $Z_n$ is equal for two such paths from this entrance exactly when their quantities
$$
 2^t(z+e)+\sum_{i=1}^t2^{t-i}\epsilon_i \pmod m \tag{2}
$$
agree. In particular
$$
 \begin{aligned}
 T_e^{n-i}(z_i+v)=T_e^{n-j}(z_j+w)
 \quad\Longleftrightarrow\quad
 2^{t-i}(z_i+v+e)\equiv 2^{t-j}(z_j+w+e)\pmod m
 \end{aligned} \tag{3}
$$
whenever $1\le i,j\le t$, $|v|,|w|\le R$.

The theorem also permits an arbitrary prescribed lower bound on the number of successful blocks per tuple, fixed independently of $M$, by repeating the tests on the full list for each further success, increasing the total number by a constant factor. Statements about errors describe identities of ordinary iterates after the errors cease. They give no permission to change the drift of a physical orbit.

## 2. Proof

Use the construction of [IndividualWords, Sections 2–3](IndividualWords.md), now keeping tuples of offsets. For each such tuple the $k$ singleton sets of its coordinates satisfy the first-image diameter condition in [SimultaneousIntervals, Section 1](SimultaneousIntervals.md). In a progression of $L$ drift options of step $D$, take a consecutive interval of length $L$ inside their span and the required residue class there. By Sections 6 and 7 of that note a fraction at least
$$
 \theta=b^{-C A^{1/2+\eta}\log(2A)}=L^{-o(1)}
$$
of the original options realize (2) in local coordinates, with $C$ sufficiently large depending on $b,k$. The bound on logarithmic size there holds with exponent $1/2$: the drifts and offsets are $O_b(H)$ and $\log_b(2+O_b(H))\le L^{1/2}$ eventually. This application is uniform over all tuples. Local drifts in this proof exceed $L$.

For precision, take the number of tests to be
$$
 t_0=\lceil (k+1)\theta^{-1}\log(4H)\rceil,\qquad k_0=\lceil 2\log_b H\rceil .
$$
Here $Lt_0=O_{b,k}(L^{1+o(1)}\log H)=o(H)$. Use $K=k_0+(2D+2)Lt_0+6$, the first multiple $U b^K$ strictly above $M$ and $E=e+s(U)$. Start at $d_0=E+2DLt_0+1$ and take the successive parameters of IndividualWords. All choices satisfy $L<d_i$, $d_i+Dk_i<2H$ and $b^{k_i}\ge H^2$. The first $n$ steps, including all errors, fit in the block because
$$
 2H+2Hn+R<H^2,\qquad R<L .
$$
In particular errors cannot move the path below the left endpoint. The residue of the physical origin plus the external drift is the local drift modulo $m$. This gives (2) at the physical coordinates.

At block one include all tuples with offsets below $2H$. Choose one parameter covering at least a fraction $\theta$ of the current list by averaging. Propagate every remaining tuple by **ordinary** first exits, ignoring the perturbations. After $t_0$ choices the list has size at most $(2H)^k(1-\theta)^{t_0}<1$. Place the prefixes as in IndividualWords. The full construction fits below the upper endpoint of (1). The actual entrance tuple at each block is among those propagated until a success. Using just one error at a time gives (3). $\square$

## 3. A quantitative separation required of nonmeeting orbits

For any visit $z_i$ as in (3), every point $z_i+u$ with $|u|\le R$, $m\mid u$ has the same meeting class as $z_i$, by comparing at the same assigned index. Consequently if two of the specified orbits never meet, then for their successful segments
$$
 |z_i-z'_j|>2m\lfloor R/m\rfloor
 \quad\text{whenever }1\le i,j\le t,\quad z_i\equiv z'_j\pmod m. \tag{4}
$$
Otherwise the two neighborhoods contain a common point of this phase. In fact every such $z_i$ is farther than $R$ from **every** visit of that phase on any different orbit class, including visits outside the chosen segment.

Taking $L=\lfloor H^{1/2}\rfloor$, one obtains $t\gg_{b,k}(\log H)^\eta$ consecutive visits and $R\gg_{b,k}(\log H)^\eta\log\log H$, with the block inside $(M,M+b^{H^{1/2+o(1)}})$. Thus at fixed drift the distance from a visit on one river to the nearest visit of the same phase on another river of the same label, if they never meet, has limsup at least a positive constant after division by
$$
 (\log\log z)^{\eta(b,1)}\log\log\log z
$$
as the visiting position $z$ tends to infinity along any phase. For this last assertion apply the theorem to the first orbit alone. Each long segment includes every phase of its label. Alternatively taking $L=\lceil(\log_b H)^3\rceil$ gives a shorter search interval of length at most $b^{(\log H)^{4+o(1)}}$ with a smaller but still unbounded forced separation.

The result allows the disjoint orbits to pass the chosen block far apart. It does not bound how close an arbitrary pair must come inside it.
