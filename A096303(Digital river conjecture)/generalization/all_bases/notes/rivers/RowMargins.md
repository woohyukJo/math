# Large intervals on both sides of the row, from the jumps of a reverse envelope

**Status.** Hand proof candidate using the local integer certificates of [ThirdPassage](../comparison/ThirdPassage.md) and [UpperDigit](../comparison/UpperDigit.md). It applies in every integer radix $b\ge11$. At a fixed base the result holds for a set of heights of natural density one. The total loss of digits on the left is of iterated-logarithm size, while the right interval retains a fixed fraction of the whole row.

Let $D=b-1=2^\alpha m$, with $m$ odd. Write $s=s_b$, $F(x)=x+s(x)$, $T_e(x)=F(x)+e$ with fixed $e\ge0$, and put
$$
       A=\lceil b/3\rceil,\quad B=\lceil3b/8\rceil,\qquad
                 f=b-A-B,\qquad I=\max(1,\lfloor b/12\rfloor-2).
$$
Thus $f\ge2$ for $b\ge11$. Indeed the ceilings cost less than two units in total and $7b/24-2>1$ in this range.

## 1. Statement

For a set of positive integers $h$ of density one, put
$$
     P=b^h,\quad Q=P/b,\quad d=P-Dh+B .
$$
There are positive integers $u,g$ and $N=b^{h+u}$ with
$$
 \sqrt h\ll_b u\ll_b \sqrt{h\log\log(10+h)},\qquad
                    g=(\log_b^* h)/D+O_b(1) .                     \tag{1}
$$
As usual $\log_b^*$ counts base-$b$ logarithms needed to get to at most one. Consider all local starts $iP+y\ge0$ with
$$
 \begin{gathered}
 0\le i\le N/b^2,\qquad
                   -P/b^{g+3}\le y\le (f-1-1/b)Q,\\
 \text{also allowing}\quad (f-1-1/b)Q<y<fQ\quad\text{if }i\le I .
 \end{gathered}                                                     \tag{2}
$$
At the single local drift $d$, the **first** crossing of $NP$ takes exactly $N-i$ steps, with offset in
$$
                           [0,P b^{-h^{1/3}}].                      \tag{3}
$$

There is a placement at external drift $e$, with a common origin $Y$ divisible by $NP$ and a common $n\le P$, such that any two starts $X=Y+iP+y$, $X'=Y+i'P+y'$ from (2) have
$$
 \boxed{\quad T_e^{N-i+n}(X)=T_e^{N-i'+n}(X')
 \quad\Longleftrightarrow\quad
 2^{-i}(X+e)\equiv2^{-i'}(X'+e)\pmod m .\quad}                      \tag{4}
$$
Thus the row correction, including its sign, is known. The assertion is simultaneous in all labels. The convention on inverse powers uses odd $m$.

On the first row the guaranteed fraction to the right is
$$
                        f/b\ge 7/24-2/b .
$$
Compared with [LinearWindows](LinearWindows.md) we can use an explicit right fraction at this full range of bases. Compared with the left scale in [BroadRows](BroadRows.md) the loss on the left drops to (1). The jump argument below also allows the wider right-hand bounds of BroadRows at the bases satisfying its hypotheses, by using their two costs in Section 3.

## 2. Choosing a jump on a set of density one

Take a large dyadic interval $H\le h<2H$. Use **one floor** $L=H^3$ throughout it. Put $G(x)=\max_{0\le z\le x} F(z)$. For each nonnegative integer $a$ use the maximum $R_a(L)$ of the envelope
$$
                  W'=\max(L,G(W)+a-s(t)),\quad W_{\rm start}=L ,
$$
over decreasing consecutive clock lists. Use any length and nonnegative arguments, as in [AnyStride](../comparison/AnyStride.md). These maxima are finite. Write $\ell_a$ for the least exponent with $R_a(L)<b^{\ell_a}$. There is an $a_{\max}=O_b(\sqrt{H\log\log(10+H)})$ with $\ell_{a_{\max}}>3H$. Indeed the lower bound (2) of [AdaptivePrefixes](../comparison/AdaptivePrefixes.md) already applies at floor one. At the other end $\ell_0=O_b(\log H)$ by (2) of AnyStride.

Discard heights at distance at most $10 H^{1/3}$ from **any** $\ell_a$ for $0\le a\le a_{\max}$. This discards at most
$$
              O_b(H^{5/6}\sqrt{\log\log(10+H)})
$$
heights. Summing over dyadic intervals gives density zero. At a remaining height, choose $a$ least with $\ell_a>h$. Then
$$
 \ell=\ell_{a-1}<h-10H^{1/3},\quad
      R_a(L)\ge b^{h+10H^{1/3}-1},\qquad
        \sqrt h\ll_b a\le a_{\max}.                               \tag{5}
$$
The lower bound on $a$ follows from (9) of AnyStride with floor $H^3$. This use of the order of the limits is important. The envelope and the exceptional set are defined on a dyadic interval before choosing $h$ in it.

There is a witnessing decreasing list of depth at most
$$
                      n_0=\ell+\lceil a/D\rceil+C_b                \tag{6}
$$
for the large peak in (5). Here is the precise use of [AnyStride, Section 3](../comparison/AnyStride.md). At depths $j\ge n_0$ the complete decreasing list from $b^\ell-1$ joins the list from $L$ before crossing $b^\ell$. This is the complementary increasing comparison (7) there, with coefficient $D(j-\ell)-a$ at least its fixed recovery margin. Repeating the earlier subdivision proof, in a list of depth $j+1$ each nonfinal child has peak below $b^\ell$ from the floor and an inherited height below $b^\ell$ returns to the floor before passing this bound. The final child, at coefficient $a$, also joins the run from the floor before reaching $b^\ell$. Thus an attainment above $b^\ell$ at any larger depth is already possible at depth $n_0$. Every list is included in a complete one by monotonicity with restarts. Increase the integer $C_b$ if necessary.

Set
$$
      u=\lfloor(a-1-B)/D\rfloor,\qquad A'=Du+B,\qquad N=b^{h+u}.
$$
Thus $1\le a-A'\le D$, and $n_0\le h+u-3$ for all sufficiently large retained heights by (5). Use the sparse ceiling of [RowSpeed, (2)](../comparison/RowSpeed.md) at floor $2L$, taking integers $M,J$ with
$$
 2L\le M<(b+1)2L,\qquad G(M)\le M+J,\qquad
                        J=\log_b^* h+O_b(1).
$$
Put $g=\lceil(J+a-A')/D\rceil$, $E=P/b^g$. These are the parameters in (1).

## 3. Two sides of the row

Assign the row index $i$ and increase the index by one on each physical step. For $0\le y<P$ and for $y=-1-v<0$ with $0\le v<P$ the respective rules are
$$
 \begin{aligned}
 y'&=F(y)+s(i)-Dh+B=F(y)+A'-s(N-1-i),\\
 v'&=F(v)-B-s(i-1).
 \end{aligned}                                                     \tag{7}
$$
Only the input sign is used. A switch starts at magnitude $O_b(h+u)<L$. By UpperDigit and (5) any new negative portion has depth $O_b(h)$ and any new positive portion stays below $b^\ell$. The latter includes an entry at the terminal clock. All these uses are up to a first proposed exit from the chart.

**Right inputs.** For $i\le I$, complement at $V=fQ$ by writing $w=V-1-y$. Up to switching or leaving this strip the first rule gives
$$
                       w'=F(w)+b-f-B-s(i)=F(w)+A-s(i).
$$
Here $s(V-1)=Dh-(b-f)$. ThirdPassage gives the switch by clock $V$ without an earlier exit upwards in $y$.

For any other allowed row, first wait until row $N/b^2$. While still nonnegative the input cannot reach $(f-1)Q$. To see this take the pivot $V_0=(f-1-1/b)Q$, divisible by $P/b^2$, with $s(V_0)\le2D$. Before this waiting time the leading two digits of $N-1-i$ in (7) are $D,D$. Every portion of nonnegative excess over $V_0$ therefore has upper coefficient at most $A'$ on the remaining decreasing clock, starting from the floor $L$ or below. Its peak is below $b^\ell<P/b^2$. At row $N/b^2$ complement at $V=(f-1)Q$. For the next $V$ inputs $s(N/b^2+j)=1+s(j)$, so the coefficient on the increasing clock from zero is again $A$. This proves the switch by $N/b^2+V$.

**Left inputs.** Initially $0\le v<E/b^3$. Until this negative portion ends, UpperDigit gives
$$
                  v\le 2b^2 E/b^3<E/2
$$
for large $h$. On this portion put $z=E-1-v=E+y$. Complementing both axes gives
$$
                z'=F(z)+A'+Dg-s(N-i),\qquad A'+Dg\ge a+J .        \tag{8}
$$
Suppose the negative portion persists to the terminal row. The decreasing clocks $b^{n_0}-1,\ldots,1$ in (8) are all present by (6), since $i$ started at most at $N/b^2$. On this list compare with the witness from (6), with $W$ initialized at $L$. We have $W-z\le M$ throughout. Indeed, a floor value satisfies this directly. For an input $x\le W$ attaining $G(W)$, if $x\ge z$ use
$$
                F(x)-F(z)-J\le F(x-z)-J\le M.
$$
If $x<z$, use $F(x)-F(z)\le s(x)\le D\ell_a<M$, since $W<b^{\ell_a}$ and $\ell_a=O_b(H\log\log(10+H))$ by (9) of AnyStride. Thus $W<E+M$ at every available point. The possibly missing last input at clock zero can add at most $D\ell_a+a$ or restore the floor. Both bounds contradict (5), proving a switch. The sign convention with $N-i$ in (8) explains why it would be incorrect just to use clock zero as one more physical step.

**The end of the block.** On the last $h^3$ inputs the two clock digit sums $s(i),s(i-1)$ are $D(h+u)-O_b(\log h)$. A positive input cannot switch back there since $Du\gg_b\sqrt h$. A negative portion from an earlier switch has depth $O_b(h)$ and must end within these steps. An original negative portion reaching this range also ends by the terminal row by (8). Thus the terminal position is nonnegative relative to row $N$ and the bound $b^\ell$ applies. In every earlier row $y<P$, so this is the first crossing of $NP$. Since $b^\ell\le P b^{-h^{1/3}}$ this proves (3).

## 4. Merging the rows

Use [DelayedRemainder](DelayedRemainder.md) near $P/3$ to choose $d_*\in[P/3,P/2]$ with $d_*\equiv d+1\bmod D$. Its first interval of nonnegative inputs extends beyond (3): the loss in digits is at most a fixed power of $1+\log h$, which is less than $h^{1/3}$ eventually. Thus at one common clock $n\le P$ the inputs in (3) coincide within each residue modulo $m$, and only then.

Take $V$ the repunit of length $d_*-e$, $\tau=(d+1-d_*)/D$, and $Y=(V b^\tau-1)NP$. At $Y$ the local drift is $d$, and at $Y+NP$ it is $d_*$ through a width $b^\tau NP$. The positions of (2) stay inside the first block until the claimed exit. All subsequent steps used to reach the common clock fit in the second block, by $d_*\le P/2$, $n\le P$ and the digit bound through $2P^2$. The residue at the second origin is $2^{N-i}(X+e)\bmod m$ after adding its local drift. This proves (4).

## 5. Varying the costs

For clarity the two inputs used for width can be specified independently. At a fixed base suppose the nonnegative comparison at cost of subtraction $B$ has peak $O_b(1+H)$ from any floor $H$, and the increasing comparison at coefficient $A$ passes each simple target from clock zero and any height at least a constant, staying nonnegative up to the hit. Then for fixed integral $A,B$ with $2\le b-A-B\le b$ we may use the same argument on **all** rows through $N/b^2$ with right width
$$
                           (b-A-B-1-1/b)Q .                         \tag{9}
$$
Indeed in the second right test in Section 3 the input to the increasing comparison is at least $P/b^2-b^\ell-1$. Use a fixed additional number of lost digits on the left, depending on the linear peak constant, so the initial negative depth stays below $E/2$. The proof of (8) is unchanged. A restriction of the tests to the negative lifted cycle of a prescribed label works on stable starts by the phase computation of [BroadRows, Section 3](BroadRows.md). In particular the costs from the asymptotic comparison there can be used with these jump heights. Any fixed positive fractional slack absorbs the row rounding. The proof for the explicit $A,B$ of (1)–(2) needs no such phase restriction.

The [checks](verify_row_margins.py) cover the two complement clocks, a missed final input of the decreasing list, the loss on changing the power, the physical translations and the monotone comparison to an upper witness. Nothing here asserts that all earlier orbits enter the union (2). The left radius is also allowed to shrink relative to $P$. A separate argument is needed to identify unequal corrected residues on a label.
