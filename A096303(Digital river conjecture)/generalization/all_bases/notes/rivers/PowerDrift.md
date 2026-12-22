# One drift for a power-sized interval in every base

Fix $b\ge2$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_d=F+d$. The time of a meeting in this note is the same for all starts.

**Theorem.** For every sufficiently large integer $J$ and every prescribed residue modulo $D$, one can construct an integer $d$ in that residue, $J\le d<2J$, and a time $n\le 2J^{1/4096}$ such that for all integers $0\le x,y\le J^{1/16384}$,
$$
 T_d^n(x)=T_d^n(y)\quad\Longleftrightarrow\quad x\equiv y\pmod m. \tag{1}
$$
No optimization of these exponents is intended. The choice of $d$ works for the entire initial interval at once. Its size is much greater than the width of the interval, so (1) alone does not connect different residues at different times.

We write positions relative to $iPZ$, where $P$ is a power of the base and $d=PZ-U-C$. The key quantity is $s(iZ)-U-C$. For most early times it is negative enough to push positive offsets down. The borrow for negative offsets pushes them up. After this has reduced the width, two prescribed changes in $s(iZ)$ take every offset to the vicinity of a much smaller carry. A final sequence of folds merges the remaining positions. All changes are encoded in one $Z$.

## 1. Parameters and the last digits to be chosen

Put
$$
 M=\lfloor\log_b J\rfloor,\quad L=\lfloor M/4096\rfloor,\quad
 N=b^L,\quad P=N^{10},\quad
 r=\lceil(3/2)\log_b L\rceil,\qquad B=b^r .
$$
We will cover $0\le x\le b^{L/3}$, which includes the interval in (1) for large $J$. We work through time $N+L^3$ at most. Choose $0\le\theta<D$ so that $-\theta$ is the requested residue and set
$$
 C=3DL+\theta,\quad A=D\lceil(5/4)\log_b L\rceil+\theta,\quad
 j_1=\lceil B/(DL)\rceil+10 .
$$
Here $j_1=O_b(\sqrt L)$, $A=(5/4)D\log_b L+O_b(1)$, and $C-A$ is a multiple of $D$.

We first specify a small integer $V$ with some of its digits still free. Set $j_0$ to the least multiple of $b$ at least $L^2$, and put
$$
 n_0=\lceil(1+\log(2+\log L))^2\rceil,\quad
 H=\lfloor L^{9/10}\rfloor,\quad G=\lfloor L^{19/20}\rfloor .
$$
For each $j$ with $j_0<j\le j_0+n_0$ and $b\nmid j$ use $H$ copies of the pair in [MultipleSums](MultipleSums.md) for that coordinate, with multiplier bound $L^3$. Concatenate these slots as $V_1$ and denote the all-minus version by $V_0$. Their length is $O_b(n_0 H\log L)=o(G)$.

Put $g=\lceil 4\log_b L\rceil$ and concatenate $V_1$ with the **fixed** slot $b^G-1-b^g V_0$ above it, giving $V$. The same complementation as in (1) of [WindowChange](WindowChange.md) gives
$$
 s(jV)=DG+D l_j\qquad(1\le j\le j_0+n_0), \tag{2}
$$
where $l_j$ may be set independently to any integer from $0$ to $H$ at the indicated coordinates, and is zero elsewhere in this range. Indeed $jV_0 b^g+j-1<b^G$ and $j<b^g$. A changed coordinate has no effect below it, and its only possible effects above it are at multiples of that coordinate. No proper multiple occurs in the specified final range. In particular $s(V)=DG$ and $V<b^{2G}$.

Two facts will be used:
$$
 \begin{aligned}
 s(iV)&\le D(L+2G+1) &&(1\le i\le N),\\
 s((N+j)V)&=2DG+D l_j &&(1\le j\le j_0+n_0).
 \end{aligned} \tag{3}
$$
The second identity follows from $jV<N$ and (2). The first bound holds for all choices of the $l_j$. Until the last part of the proof we may cover every such choice by a single interval.

## 2. Placing the larger slots

Take 32 copies of the four-slot construction in [WindowChange](WindowChange.md), each slot having length $10L$. Use 16 copies with $S=L^3$ and 16 with $S=j_1$. Choose their amplitude parameters to sum respectively to
$$
 a_1=(C-A)/D-2G,\qquad a_2=L .
$$
These are nonnegative and at most $16\lfloor L/4\rfloor$ for large $L$. Each group can therefore take the indicated sum. Let $E_i$ be the sum of their changes. Then
$$
 E_{N+j}= D a_1+DL\,{\bf1}_{j\le j_1}\quad(1\le j\le L^3). \tag{4}
$$
Among $1\le i\le N$, $E_i=O_b(L)$, and it is zero except for at most $b^{\lfloor L/3\rfloor} L^3$ indices. It is zero throughout the last $\lfloor b^{L/2}\rfloor$ of these times.

To locate the drift, put $R=b^{M-2}$ and $p=\lceil J/R\rceil+1$. Reserve $pR$ as the top part of $PZ$. From the bottom of $Z$ concatenate the following slots of $10L$ places:
* $N^2-1$,
* the complementary slot $\widehat p$ from WindowChange,
* the 128 slots of the preceding paragraph,
* $V$.

Above these slots pad with zeros up to the digit position of $pR/P$, and put $p$ there. There is room because the slots use $1310L$ places and $M-2-10L>1310L$. All products by $1\le i\le N+L^3$ fit in their slots, and the leading product $ip$ is unrestricted. The bottom slot gives $s(i(N^2-1))=2DL$ by complementation and makes $Z$ coprime to $b$. The second slot together with the leading part contributes $8DL$. We obtain
$$
 s(iZ)=U+E_i+s(iV),\qquad U=(2+8+32\cdot16)DL=522DL . \tag{5}
$$
Since $E_1=0$ and $s(V)=DG$, we have $Z\equiv0\bmod D$. Finally put
$$
 d=PZ-U-C .
$$
Then $d\equiv-\theta\bmod D$. Also $J+R\le pR\le J+2R$, the other part of $PZ$ is $o(R)$, and $2R\le J/2$. This proves $J\le d<2J$.

## 3. The first compression

For a start $x$ in the specified range write $T_d^i(x)=iPZ+z_i$. Initially
$$
 z_1=F(x)-U-C .
$$
As long as $|z_i|<P$, (5) and the borrow across $P$ give
$$
 z_{i+1}=\begin{cases}
 F(z_i)+h_i,&z_i\ge0,\\
 z_i+10DL-1+D\nu_b(i)-s(-1-z_i)+h_i,&z_i<0 ,
 \end{cases}
 \quad h_i=E_i+s(iV)-C. \tag{6}
$$
Indeed $\nu_b(iZ)=\nu_b(i)$ and $s(iZ-1)=s(iZ)-1+D\nu_b(i)$.

Use temporarily the bound $|z_i|\le b^{(9/20)L}$ through time $N+1$. For $1\le i\le N$ with $E_i=0$, (3) gives
$$
 -C\le h_i\le -2DL+o_b(L) .
$$
A nonnegative input decreases by at least $DL$ and cannot cross below $-C$. A negative input increases by at least $DL$ and cannot cross above $11DL$. These facts follow from $s(|z_i|),s(-1-z_i)\le (9/20)DL+D$ when the respective arguments are used, and $\nu_b(i)\le L$. In particular $[-C,11DL]$ is preserved at these steps.

At an exceptional index the absolute change is $O_b(L)$. The initial magnitude is at most $2b^{L/3}+O_b(L)$. Therefore the whole peak is $O_b(b^{L/3}L^4)=o(b^{(9/20)L})$ by summing only exceptional changes and using the invariant interval at other steps. This validates the temporary bound by first crossing. The last $\lfloor b^{L/2}\rfloor$ undisturbed steps now give
$$
 -C\le z_{N+1}\le11DL . \tag{7}
$$

## 4. Moving to a smaller carry

For $i=N+j$, $1\le j\le j_0+n_0$, we have from (3) and (4)
$$
 h_i=-A+DL\,{\bf1}_{j\le j_1}+D l_j. \tag{8}
$$
For the first $j_1$ of these steps the added constant is $DL-A$. Any negative input in (7) becomes positive in one step. A nonnegative input gains $DL+O_b(\log L)$ as long as it has size $O_b(L^{3/2})$. The exceptional first step from below can add an extra $O_b(L)$, and every gain is at least $DL-A$. Thus
$$
 0\le z_{N+j_1+1}-B\le O_b(L).
$$
For the lower bound use $-C+j_1(DL-A)\ge B$ for large $L$. For the upper bound sum over $j_1=O_b(\sqrt L)$ terms, with rounding cost $O_b(L)$. The size assumption is valid by induction, for instance with a provisional ceiling $3B$ and the same sum. All these inputs remain below $P$.

Now $l_j=0$ through $j_0$. Write $z_i=B+w_i$. While $|w_i|<B$, the updates for $j_1<j\le j_0$ are
$$
 w_{i+1}=\begin{cases}
 F(w_i)+1-A,&w_i\ge0,\\
 w_i+Dr-s(-1-w_i)-A,&w_i<0 .
 \end{cases} \tag{9}
$$
For $0\le w_i\le O_b(L)$ the first line decreases by at least 1 for large $L$ and leaves $w_{i+1}\ge1-A$. On $1-A\le w_i<0$ the second line increases by at least 1, since $Dr-A=(D/4)\log_b L+O_b(1)$ and $s(-1-w_i)=O_b(\log\log L)$. It leaves $w_{i+1}\le Dr-A$. These bounds validate $|w_i|<B$. In $O_b(L)$ steps we have entered the invariant interval
$$
 I=[B+1-A,\ B+Dr-A] \tag{10}
$$
for $z_i$. In particular $z_{N+j_0+1}\in I$ for **every** choice of the still free digits of $V$. The interval has width at most $Dr$.

## 5. Choosing the final digits

We now begin with the **entire integer interval** $I$ at time $N+j_0+1$. This makes the following choice independent of any earlier effects of the digits on the orbits. In (6) and (8) only the positive rule is needed from here on:
$$
 z_{N+j+1}=F(z_{N+j})-A+D l_j .
$$
Indeed $n_0 A=o(B)$ bounds the total possible decrease, and $n_0(DH+O_b(\log L))=o(B)$ bounds the total possible increase up to the first crossing of $2B$. Thus all these positions lie between zero and $2B<P$.

We use the groups of [ChosenDrift](ChosenDrift.md), Sections 1, 3 and 4. The first adjustable translation is made on the update at $j=j_0+1$, which is not divisible by $b$. Its output interval has width bounded by the width of the set in (9) on $I$, hence at most $Dr$, since $D l_j$ is a common translation. For the following inputs group $j,j+1$ together whenever $b\mid j$ and take one input otherwise. At the beginning of each group the preceding $l_{j-1}$ allows the least input to move in a progression of step $D$ and length $H+1$. For a two-input group the intervening $l_j$ is zero, so the second-step bound of ChosenDrift uses the case of a fixed intermediate addition.

For clarity, a group starting with width $W$ above a fixed threshold requires a modulus with exponent $R'=\lfloor W/(2D)\rfloor+2$ and $H\ge4b^{R'+5}$. It gives width at most $3W/4$ by the carry fold and the precaution for the second step. Here
$$
 4b^{R'+5}\le 4 b^{r/2+7}=O_b(L^{3/4})<H
$$
throughout these folds. Once the width is bounded, the pair placements of ChosenDrift need only bounded moduli. They identify all points of $I$ with equal residue modulo $m$ after the preliminary $\alpha$ steps for the factor $2^\alpha$ of $D$. The required $O_b(1+\log(2+r))$ steps, including the first translation, fit in $n_0$ for large $L$. Unused $l_j$ can be set to zero.

This constructs a single $V$, hence a single $d$. For positions coming from starts congruent modulo $m$ the offsets at (10) are congruent modulo $m$ because differences double modulo $D$ at every actual step and the reference position at a fixed time is common. The construction for the whole of $I$ therefore gives their equality. The converse in (1) follows from invertibility of 2 modulo $m$. The time used is at most $N+j_0+n_0+1\le2N\le2J^{1/4096}$. $\square$
