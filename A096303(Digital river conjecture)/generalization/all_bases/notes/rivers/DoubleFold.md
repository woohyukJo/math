# Removing a high carry with two shorter carries

Fix $b\ge3$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and $T_d=F+d$. A carry of height $k$ in adding $D$ occurs on an edge
$$
 x=B-u,\quad y=B+D-u,\qquad 1\le u\le D,\quad
 B=U b^k,\quad U\ge1,\quad b\nmid U .
$$
The first two images differ by $(k-2)D$ in reversed order. Placing a single fold at that gap by [DigitSteering](DigitSteering.md) costs a drift interval of length about $b^k$, up to polynomial factors. We use two carries of the **same** shorter height. Two independent digit sums of consecutive high parts supply the controls.

## 1. A four-step meeting

Fix a constant $C_*>0$. Let $p$ tend to infinity and take
$$
 B\le C_* b^p,\qquad k\ge 12p/25,\qquad t=\lfloor 19k/20\rfloor.
$$
In **every** interval of $b^t$ consecutive nonnegative drifts bounded by $C_* b^p$, in **any** prescribed residue class modulo $D$, some $d$ gives
$$
 T_d^4(x)=T_d^4(y). \tag{1}
$$
The lower threshold on $p$ depends only on $b,C_*$. The drift may depend on the edge. In particular we do not assume any special form for the exponent $k$ or any bound independent of $p$ on the digit sum of $U$.

The ratio $12/25$ lets us handle the remaining heights by a single fold at a smaller cost than the square root of $b^p$. See [CausalEdges](CausalEdges.md) for the application. The constants have slack.

## 2. Two crossings of rows of width $b^r$

Put
$$
 c=s(B)+2D-2u,\qquad g=D(k-2).
$$
Then $F(y)=B+c$ and $F(x)=B+c+g$. Choose positive depths $a_1,a_2$ and integers $r,V$ below, with $r=k/2+O_b(\log k)$, $V\equiv1\bmod b$. Write
$$
 C=c+a_1,\quad B+d=V b^r-C,\quad
 V_i=iV-(i-1)B/b^r .
$$
At step one, in order from $y,x$, the positions are
$$
 V b^r-a_1,\qquad V b^r+g-a_1.
$$
We will have $0<a_1<g$. Every small offset occurring in the next two updates is $O_{b,C_*}(k)$, so the chart fits. If the first high digit sum is chosen to satisfy
$$
 s(V)=2a_1-Dr+1+s(a_1-1)+c-a_2, \tag{2}
$$
the next positions are
$$
 V_2 b^r-a_2,\qquad V_2 b^r+g_2-a_2,\qquad
 g_2=g-Dr+1+s(a_1-1)+s(g-a_1).
$$
In fact the digit sum on the lower side is $s(V)-1+Dr-s(a_1-1)$, and on the upper side it is $s(V)+s(g-a_1)$. Since $V_2\equiv2\bmod b$, it too has nonzero last digit. With $0<a_2<g_2$, at step three the first position and the signed difference are
$$
 \begin{aligned}
 X_3&=V_3 b^r-a_2+Dr-1-s(a_2-1)-C+s(V_2),\\
 g_3&=g_2-Dr+1+s(a_2-1)+s(g_2-a_2).
 \end{aligned} \tag{3}
$$
Thus $s(V)$ controls the second crossing and $s(V_2)$ can place the last pair without changing its difference. The residue required of $d$ is imposed in advance, since (2) gives
$$
 d\equiv s(V)-s(B)-C\equiv 2a_1-a_2-s(B)\pmod D. \tag{4}
$$

## 3. Choosing the depths and the common height

Let $I$ denote the drift interval. Put $l=t-2$. Choose $W\ge1$ with
$$
 [(W-1)b^l,(W+1)b^l]\subset B+I
$$
where the intervals denote integer points. This is possible by the length of $I$. Put $V=W b^{l-r}+\lambda$ with $0\le\lambda<b^{l-r}$ still to be chosen. Then $d\in I$, since $0<C=O_{b,C_*}(k)<b^l$. Our target in (2) for $s(\lambda)$ is near half its full digit capacity.

More precisely choose $\xi$ by
$$
 (5\xi/2-1)Dk=s(W)-c+D(l-k/2)/2 .
$$
We have $0.04\le\xi\le0.96$ for large $p$. Indeed $s(W)\le D(p-l)+O_{b,C_*}(1)$, and $0\le c\le D(p-k)+O_{b,C_*}(1)$. Dividing the right side by $Dk$ bounds it below by $1-25/12+0.225-o(1)>-0.90$ and above by $25/12-0.95+0.225+o(1)<1.40$. Take
$$
 a_1=\xi Dk+O(1),\qquad a_2=(1-\xi)Dk/2+O_b(1)
$$
by rounding, adjusting $a_2$ for (4).

Hold these depths fixed. Increase $r$ in unit steps from $\lfloor(k-2)/2\rfloor$ until $g_3\le0$. Initially $g_3>0$. In the range $r=k/2+O_b(\log k)$ the two signs are as required, since $g=Dk+O_b(1)$, $g_2=Dk/2+O_b(\log k)$ and the depths stay strictly inside with linear margins. In that range all the small digit sums in the two gap formulas are $O_b(\log k)$, so a sufficiently large multiple of $\log k$ steps suffices. Both gaps are multiples of $D$ by their formulas. When $r$ increases by one, $g_2$ drops by $D$ and $g_3$ drops by **at most** $3D$, using
$$
 s(z-D)\ge s(z)-D\qquad(z\ge D).
$$
Monotonicity is unnecessary. At the first nonpositive value,
$$
 g_3\in\{0,-D,-2D\}. \tag{5}
$$
With this $r$, (2) asks for
$$
 s(\lambda)=2a_1-Dr+1+s(a_1-1)+c-a_2-s(W)
            =D(l-r)/2+O_b(\log k). \tag{6}
$$
This proves that the target has room on both sides even when $s(W)$ or $s(B)$ is extreme.

## 4. Setting the second digit sum

For $g_3=0$ there is nothing further to impose. Otherwise put $G=-g_3$ and $R=1+G/D\in\{2,3\}$. We need
$$
 X_3-G\equiv b^R-1\pmod{b^{R+1}}. \tag{7}
$$
Indeed the pair then straddles a multiple of $b^R$ of exact height $R$, with lower point one below it. The signed gap on the next step is $G+1+s(G-1)-DR=0$, since $s(G-1)=D-1$ for $G=D,2D$.

Choose $\lambda$ with last digit 1 and leading digit zero in its $l-r$ places. Then $2\lambda<b^{l-r}$ and
$$
 s(V_2)=s(2W-B/b^l)+s(2\lambda).
$$
The high coefficient is positive by the placement of $W$. In (3) only $s(V_2)$ matters for the adjustable part of (7), since $r>R+1$.

Use $b^{R+1}-1$ disjoint two-digit fields above the units place, each containing one of
$$
 j=\lceil b/2\rceil,\qquad j-1+b .
$$
They have the same digit sum. Their doubles fit in the fields, and the latter has digit sum exactly $D$ higher after doubling. The lowest digit 1 doubles without a carry. Fill the remaining places apart from the leading zero to give (6), possible since the number of reserved digits depends only on $b$ and $l-r$ tends to infinity. Starting with all fields of the first type, switch as many as needed for (7). The change per field is $D$, coprime to $b^{R+1}$. Carries internal to the fixed filling do not reach the variable fields. If $g_3=0$ simply fill to (6) with the same leading and last digits. This gives (1). $\square$

### A version for other inputs

In the argument we used only $F(y)=B+c$, $F(x)=B+c+g$, the divisibility of $B$ by $b^l$, the bound $B=O_{b,C_*}(b^p)$ and the bounds on $c,g$. Thus the same conclusion holds if $0\le B\le C_*b^p$ is any multiple of $b^l$, $19p/40\le k\le p+O(1)$,
$$
 -O_b(\log k)\le c\le D(p-k)+O_b(\log k),\qquad
 g\in D\mathbb Z,\qquad g=Dk+O_b(\log k).
$$
Fix the implicit constants in advance. The slightly smaller lower threshold works since $1-40/19+0.225>-0.90$ and $40/19-0.95+0.225<1.40$ in the choice of $\xi$. Use $\lfloor g/(2D)\rfloor$ as the initial height and require $|C|<b^l$ in the placement step, which follows as before with $C>0$ eventually. The $O_b(\log k)$ changes are absorbed by the existing margins. In particular one can allow a fixed neighborhood on either side of a high carry and any one pair across it with difference divisible by $D$. This is still an individual choice of drift.

The [exact finite examples](verify_double_fold.py) build ordinary integers, compute all four iterates and check both high digit sums. They include both nonzero residuals in (5), small and large prefix weights and composite bases. They do not check the unbounded estimates.
