# Nearly linear intervals on both sides of every row

Let $b\ge2$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$ and $T_d(x)=x+s(x)+d$. We allow different numbers of steps. All asymptotic constants can depend on the base. Put
$$
                     A(T)=\sqrt{T\log\log(10+T)} .
$$
Here a row center is an integer multiple of a large power $P$. Consecutive rows of one track are $ZP$ apart for a multiplier $Z$. We use the longer comparison of [FirstExcursion](FirstExcursion.md) before applying [DelayedRemainder](DelayedRemainder.md).

## 1. One drift at every base

**Theorem (hand proof).** Take a sufficiently large integer $J$ and prescribe any drift residue modulo $D$. Use
$$
 \begin{gathered}
    T=\lfloor\log_b(J+1)\rfloor,\qquad l=\lceil4\log_b T\rceil,\qquad
    (1+l)^{110}\le L\le T^{1/200},\quad t=L^{50},\\
    r=T-L-t,\qquad P=b^r,\qquad X=b^{T-14t-6}.
 \end{gathered}                                                     \tag{1}
$$
There are positive constants $\gamma_b,C_b$, a common $Z\in[b^{t+L},b^{t+L+3})$ and a class of $C$ modulo $D$ with the following property. Every such $C$ satisfying $D(r-5t)\le C\le D(r-4t)$ gives a single drift
$$
                d=PZ-C-1\in[J,J+4(J+1)b^{-L})
$$
of the prescribed residue. For each $0\le a<Z$ there is one integer
$$
               b^{T+\gamma_b\sqrt T}< n_{a,C}\le b^{T+C_b A(T)}
$$
such that for **all** integer pairs
$$
   0\le i\le b^{T+\gamma_b\sqrt T},\quad x\ge0,\qquad
                       |x-P(a+iZ)|\le X
$$
on this track,
$$
       \boxed{\quad
        T_d^{\,n_{a,C}-i}(x)=T_d^{\,n_{a,C}-i'}(x')
       \quad\Longleftrightarrow\quad
                    2^{-i}(x+d)\equiv2^{-i'}(x'+d)\pmod m .
             \quad}                                                 \tag{2}
$$
The inverse powers are modulo $m$, with the empty condition if $m=1$. At the smallest $L$ each side has width $J b^{-O_b((1+\log\log J)^{5500})}$. The allowed number of rows is larger than $J$ by a factor growing faster than any power of $\log J$. The clock bound is $J^{1+o(1)}$. The sign of the interval no longer affects that width. An earlier observation strictly below $J$ was available in DelayedRemainder with a smaller width on the negative side.

**Proof.** Use DelayedRemainder with size $J+1$ and drift residue increased by one. Take its $Z,C$ and write $d'=PZ-C=d+1$. In FirstExcursion the integer playing the role of $B$ is $Dr-C-1$, and $u=T-14t$. Indeed $\lceil\log_b Z\rceil\le t+L+3$, $4Dt-1\le B\le 5Dt-1$ and $r-u=13t-L$. This verifies all of (1) of FirstExcursion since $L=o(t)$, $t\le T^{1/4}$ and the ceiling cost is $O_b(1+\log_b^* r)$.

Take $\nu,I_a$ there. With $\gamma_b$ reduced from its value there, every input here qualifies because $L+t=o(\sqrt T)$. Until the common crossing of $P b^\nu$, its track has centers strictly below that power and its displacement is strictly less than $P$. Thus the crossing is the **first** one, after $I_a-i$ steps, with offset
$$
                   x_1=a'P+y,\quad a'=a+I_aZ-b^\nu\in[0,Z),\qquad
                             0\le y<b^{T-14t}.
$$
The nonnegative sign here includes $a'=0$. For the following block of width $P b^\nu$ the drift in offset coordinates is $d+1$. The input is in row zero of track $a'$ for DelayedRemainder, on the original wider, positive side. Use its meeting time $n'_{a',C}<J+1$. The continuation fits in the block: $x_1=O_b(J)$, and for the first $J+1$ steps each jump in it is $O_b(J)$ while
$$
                 P b^\nu\ge b^{2r+3\gamma'_b\sqrt r}\gg J^2
$$
by FirstExcursion with its constant $\gamma'_b>0$. The new phase is
$$
                 x_1+d'\equiv 2^{I_a-i}(x+d)\pmod m .
$$
Thus (2) holds with $n_{a,C}=I_a+n'_{a',C}$. Its bounds follow from those on $\nu$ since $\log_b Z=o(\sqrt T)$ and $r=T-o(\sqrt T)$. This proves the assertion.

The normalized outputs from different tracks and members of the progression still have the stronger property of DelayedRemainder. Indeed the final displacement relative to $P(a+n_{a,C}Z)$ is exactly the displacement there relative to $P(a'+n'_{a',C} Z)$. Hence these displacements agree precisely when
$$
                   2^{n_{a,C}-i}(x+d)-d-P(a+n_{a,C}Z)
$$
agree modulo $m$. This assertion about displacements does not imply a physical meeting of different tracks. $\square$

## 2. An actual carry combining all the tracks

There is a different application of FirstExcursion in sufficiently large bases. It uses **any** multiplier $Z$ in its range and a physical prefix chosen at fixed external drift $e\ge0$. Take $P=b^r$, $k=\lceil\log_b Z\rceil$, and all the parameters of FirstExcursion, (1), including
$$
              d=PZ-Dr+B,\qquad X=b^{u-6}.
$$
Impose $d+1\equiv d'\pmod D$ with $d'=P-Dr-b$. This just prescribes $B\bmod D$. One may use $B=J_0+O_b(1)$ with $J_0$ the sparse ceiling cost of FirstExcursion, choosing $u$ accordingly. For every fixed $Z$ this allows $X=P b^{-O_b(1+\log_b^* r)}$.

There is a multiple $Y$ of $P b^\nu$ such that at the one drift $e$ all the following starts are tested simultaneously:
$$
             Y+LP+y,\qquad
        0\le L\le b^{r+\gamma_b\sqrt r},\quad |y|\le X,\quad LP+y\ge0.
$$
Use any fixed nonzero label of their shifted phases. Put
$$
         j_L=\left\lceil\frac{b^\nu-L}{Z}\right\rceil,\qquad
         v_L=L+j_L Z-b^\nu,\qquad n_L=j_L+P/b+1-v_L .
$$
For every two starts on this label in the stated range,
$$
 \boxed{\quad
 T_e^{\,n_L}(Y+LP+y)=T_e^{\,n_{L'}}(Y+L'P+y')
 \quad\Longleftrightarrow\quad
      2^{n_L}(LP+y+d)\equiv2^{n_{L'}}(L'P+y'+d)\pmod m .
     \quad}                                                       \tag{3}
$$
The formula uses one time per row across **all** tracks. In particular on a track the difference of the times is prescribed by its row indices. Across tracks it also depends on the residues $v_L$.

**Proof.** Write $S=P b^\nu$ and $\lambda=(d+1-d')/D$. This is a positive integer for large $r$. With $V$ the repunit of length $d'-e>0$, put
$$
                     Y=(V b^\lambda-1)S .
$$
The prefixes give effective drifts $d$ on $[Y,Y+S)$ and $d'$ on $[Y+S,Y+2S)$. For $L=a+iZ$ with $0\le a<Z$ use the first crossing in FirstExcursion just as in Section 1. It is at $j_L=I_a-i$ steps, with offset $v_L P+z$, $0\le z<R=b^u$. Here $Z\le b^{r^{1/3}}=o(P)$ and $R=o(P)$ since the sparse ceiling cost tends to infinity. At $d'$ the meeting formula of [LinearRows, (2)](LinearRows.md) with coefficient $b$ therefore applies at row $v_L$. All these further steps fit in the second block by $S\gg P^2$. Since $Y+e\equiv d\bmod D$, the count of steps and doubling give (3). $\square$

## 3. What remains

The first result does not identify every member of a track, since the row-corrected residues must agree. The second is a genuine two-block placement, but leaves gaps between the allowed input intervals. In particular the actual first entrances from a list of earlier starts are not known to meet its hypotheses. The [integer checks](verify_first_excursion.py) cover the two time changes and the carry at the end of the first block.
