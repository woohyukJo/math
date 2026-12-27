# Which deficits can persist one unit above the first coefficient?

Let $b$ be sufficiently large, $D=b-1$, $s=s_b$, $P=b^h$, $H=Dh$, $L=\log b$. Use the negative stable lift of one nonzero doubling label of period $\ell$, with minimal rotation orbits of first unit coefficients $c_i$. Use $a_0,C,\Delta$ from [RaisedCoefficient](RaisedCoefficient.md) and $\omega=1-U-a_0/b$ of [SpeedEnvelope](../comparison/SpeedEnvelope.md). Thus $\omega\gg L^{-2}$. Take
$$
          J=\left\lfloor\frac{b\omega}{100 L^{1/4}}\right\rfloor,
             \qquad \theta=J/b,\qquad K=\lfloor J/20\rfloor .
$$

**Theorem.** Take any positive integer $M$ fixed at the given base. There is a set of exceptional heights of upper natural density
$$
                          O(\ell M/J)                              \tag{1}
$$
with an absolute implied constant. At every sufficiently large remaining height, on **every** orbit with $c=c_i<C$ use the ordinary exact comparison
$$
                 y'=y+s(y)+c+1-s(t).
$$
It can start at any clock through $P$ with $0\le y\le h^{12}$, with the normalized phase for $c+1$ in that orbit. Consider all paths with nonnegative inputs and outputs through $P$ and no hit of $P$. For their deficits $e=P-1-y(P)$ the alternatives are
$$
 \begin{array}{ll}
   y(P)<\theta P, &\\
   e=P/b^j+O_b(h) &\text{for some }1\le j\le M,\\
   e<P/b^M.&
 \end{array}                                                       \tag{2}
$$
The $O_b(h)$ term is uniform over the list, at the fixed base. More precisely the middle case uses just the actual deadline position of the continuing table at $c$, translated by a prefix. It has at most the orbit size in distinct values per $j$ and coefficient.

For $M=\lceil C_0 b/L\rceil+10$ the exceptional density is $O(\ell/(\omega L^{3/4}))$ for any fixed absolute $C_0$. In particular this tends to zero on every family of bounded periods, since $\omega\gg\ell^{-2}$ by [LogarithmicCount](LogarithmicCount.md). The statement is simultaneous over arbitrary entry clocks. The good heights do not depend on selecting particular witnesses.

## 1. Elimination of one digit

Put $B=b^n$ and let $\mathcal H_n$ be the high records at $c+1$ from [IntermediateCounts](../comparison/IntermediateCounts.md) with the present $J$. A miss is high if its actual position at time $B$ is at least $JB/b$. For the partial map $G_n$ between high records use
$$
                  Z_n=|\mathcal H_n|-|\operatorname{im}G_n^K| .
$$
On an orbit of size $u$ we have $\langle Z\rangle\le u$ by [LinearClasses, Section 2](LinearClasses.md). The internal allowance has only been reduced, and $\Delta=o(J)$, $K\sim J/20$. More explicitly the first cell from the larger entry bound $JB/b$ at $c$ has peak at most $B+(2+3\Delta)B/b+O_b(n)$ as there. This is within the original smaller allowance for the second cell since $\Delta=o(b\sigma\omega)$ in its notation. Thus the small-or-continuing dichotomy at $c$ from this entry still holds for at least three cells. The polynomial entries at $c+1$ still give projection from cut two onwards. These are exactly the two facts in the proof of the first-layer inequality $|\mathcal H_{n+1}|\le|\mathcal H_n|-Z_n+u$.

Suppose $Z_n<K$. Consider a high miss of $\mathcal H_{n+1}$, so the position at clock $bB$ is at least $JB$. If there is a low cut at $iB$ with $2\le i\le K+2$, remove time $iB$ and position $(i-1)B$ on the last nonnegative portion. The adjusted coefficient is $c$ and the entry height is at most $JB/b$. The small outcome would give height at most $(i+2+3\Delta)B+O_b(n)<JB$. Thus the continuing record applies and gives
$$
                         y(bB)=(b-1)B+O_b(n).
$$
The actual position is specified by the tag on the continuing list, independent of $i$. This is the shifted outcome of [HalfCell, Section 2](HalfCell.md), where the calculation uses only the above bounds on the chosen allowance.

If all of these cuts are high, there cannot be a later low cut, including the terminal one. The preceding chain would have at least $K+1$ vertices and end at a missing successor, forcing $Z_n\ge K$ by [QuantitativeImages, Section 2](../comparison/QuantitativeImages.md). The terminal cut therefore projects into $\mathcal H_n$ with identical absolute deficit. Indeed on its last cell the original path has no hit of $bB$, and the high miss there has a last nonnegative portion above $(b-1)B$ with polynomial entry.

## 2. A whole list of smaller orders

Exclude an order $h$ when $Z_{h-j}\ge K$ for some $1\le j\le M$ on some eligible orbit, including an arbitrary finite initial segment. The mean inequality gives (1) by a union bound, since $K\asymp J$ and the sizes of the orbits sum to $\ell$. Once the original miss is high, the preceding argument either identifies a shifted outcome or passes a **high miss** to the next smaller order. In particular no further low alternative is needed after projection. If every step projects, the deficit is less than $b^{h-M}$. This proves (2). $\square$

## 3. A window with specified width on the positive side of a physical row

For use in [the next test](MissingMiddle.md), take any integer $B_0\in[a_0,C]$ and the coefficient $A=B_0+D-1$ at speed $b$. Let $V$ be any sufficiently large power of $b$ and set
$$
       d=V-D\log_b V-A,\qquad
       m_0=\lceil C_0 b/L\rceil,\qquad \epsilon_0=b^{-m_0-6},
$$
where $C_0$ is the absolute constant of [ShorterShifts](../comparison/ShorterShifts.md). The symbol $\log_b V$ is the integer exponent here. On the label at drift $d$ suppose the shifted phase is already stable modulo $D$. In row zero we may use every $0\le x\le 2\epsilon_0 V$, and in row one every $|x-V|\le 2\epsilon_0 V$. Two such starts with equal row-corrected phase $2^{-j}(x+d)\bmod m$, $j=0,1$, meet below $V^2$.

Indeed $A=b+(B_0-2)$, and the coefficient range used in [UniformGrid, Section 2](UniformGrid.md) includes this one. For row one begin at depth $V-1-x$ and clock zero. For row zero take the first step separately and use depth $D\log_b V + A-1-F(x)$ there. Both magnitudes are below $b^{-m_0-4}V$ for all sufficiently large exponents. Use the proof of ShorterShifts at signed order $\log_b V$. The upper estimates are on nonnegative portions and apply unchanged. The physical update below zero has the extra nonnegative multiple $1+s(t)-s(t+1)$ of $D$ as in [LinearRows, (4)](LinearRows.md). Consequently the initial lower passage on translating by the first shift and the reverse bounds on any deficit at this shift are valid as well. A fresh crossing into the nonnegative side still has height $O_b(\log V)$. After the shifted barrier is started the path uses ordinary positive updates through its hit. This is the only sign change in the proof needed for using the physical rule. Thus the unique early hit per tag obtained there applies. The phase at the hit is matched by the row correction as in Section 3 of LinearRows. The hit is inside the block of length $V^2/b$, and all preceding positions are smaller.

For a bounded positive number of rows with $O_b(\log V)$ offsets about their row origins the same assertion follows directly from LinearRows with its own width. More generally any fixed finite number of rows at the given base is allowed by taking the exponent large enough.

The [checks](verify_power_deficits.py) test the repeated projection and the digit-prefix formulas at the displaced rows. The proof does not assume that a numerical order is beyond the stabilization cutoff.
