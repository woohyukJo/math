# Pairing phases by changing the row width

Let $b\ge4$, $D=b-1$, $m$ the odd part of $D$, $s=s_b$, $F(x)=x+s(x)$ and $T_e=F+e$. Let $\mathcal R$ be a nonzero doubling cycle modulo $m$. This is a sufficient condition for reducing the number of representatives of a label. It explains the shared mechanism of the base-four and decimal pairings.

## 1. Hypotheses and conclusion

Assume the [ordinary reduction](FiniteReduction.md) at coefficient $a$, with one signed output per phase on an unbounded sequence of exponents $h$. Fix $q\mid b$ with $1<q<b$, a coefficient $c$, and a subset $A\subseteq\mathcal R$ with $A\cap2A=\varnothing$. On the clock advancing by $q$ require the following.

* The [exit test](FiniteExit.md) and [bounds](FiniteBounds.md) for coefficient $c$ and phases $\mathcal P=-2A$, including the lag test. As in FiniteSigned the needed conclusions, including any additional lag restrictions forced by the exit argument, may be supplied directly.
* The bounded test for phases $-4A$ at coefficients up to and including $c$. In FiniteBounds this means using $c+1$ as its parameter. No fast or lag test is needed for these phases.
* On the same sequence of $h$, at $k=h-1$, $K=Dk+q-1$, the signed word of [FiniteSigned](FiniteSigned.md) for $q,c,\epsilon=1$ has just one output in each phase in $2A$. We require the phase sets in the clock tests to be invariant under multiplication by $2^{L_s}$ for a fixed depth $s$, with $L_n=b^n/q$.

For example the common sequence can be obtained from two finite signed starting calculations at $K_0=Dk_0-1$, $\epsilon=0$, with $k_0$ sufficiently large for both inductions. Take $h=b^{k_0},b^{b^{k_0}},\ldots$. For the second clock the last perturbation of the parameter is $q-1-D$ and for the ordinary clock it is zero.

Choose $v\in\{1,\ldots,D\}$ with $v\equiv c-a+1\bmod D$ and assume $a+v\le2D$.

**Theorem.** Under these conditions, for every fixed $e\ge0$ the number of classes on the chosen label is at most
$$
 |\mathcal R|-|A|.
$$
Each reduction joins two representatives whose shifted residues have ratio 2, with one extra iteration on the first member. In particular the count falls by half when $A$ consists of every second residue around a cycle of even length.

## 2. The second clock

Use $P=b^k$, $B=qP$, $K=Dk+q-1$, $d=B-K-c$, $M=(q+1)L_k$. Write $\rho(i)=s(qi)$. For arbitrary starts
$$
 0\le x_r\le Dk+o(k),\qquad x_r+d\equiv r\bmod m,\qquad r\in A\cup 2A ,
$$
we claim
$$
 T_d^{M+1}(x_r)=T_d^M(x_{2r})\qquad (r\in A). \tag{1}
$$

Use $Z=jB+y$. On $0\le y<B$, $s(jB+y)=\rho(j)+s(y)$ because the units digit of $qj$ is at most $b-q$ and the upper digit of $y$ in units of $P$ is at most $q-1$. On $-B\le y<0$ set $w=-1-y$ and use $s(B-1-w)=K-s(w)$. Advancing the assigned row by one gives
$$
 y'=\begin{cases}
 F(y)+\rho(j)-K-c,&y\ge0,\\
 y+\rho(j-1)-s(-1-y)-c,&y<0 .
 \end{cases} \tag{2}
$$
The phase $\chi=2^{-j}(Z+d)$ is preserved by an ordinary advance since $Z+d\equiv qj+y+1-c$. The negative chart follows $w'=F(w)+c-\rho(i)$ at $i=j-1$, with phase $2^{-i}(w-qi+c-q)=-2\chi$ modulo $m$. An upper exit through $B$ repeats one assigned row, with the new negative value $w'-B=O(k)$, and doubles $\chi$.

Every nonnegative portion beginning at most at $Dk+o(k)$ stays polynomially bounded up to row $M$. Indeed $M\le L_{k+1}$ because $q+1\le b$, and
$$
 \rho(j)=D(k+1)-q+1-\rho(L_{k+1}-1-j).
$$
Thus the reverse coefficient is the fixed integer $D-2q+2-c$. Every fresh return from the negative side is at most $Dk+O(1)$, and the reverse estimate from FiniteExit applies. In particular there are no skips.

For $r\in A$ the first negative input occurs at step $i=0$ or 1 of the chart, since a surviving first nonnegative output is $o(k)$. The exit test gives an upper exit through $B$ by clock value $qi=B$, except for its possible short negative output. In that case a bounded nonnegative coordinate in row $j\le I$ gives immediate re-entry to the negative chart at index $j$ with height $Dk+O(1)$. This forces upper exit as in FiniteReduction. Consequently the repetition is completed by row $P$. All later negative portions have phases in $-4A$ and are polynomially bounded, so there is no other repetition. For $r\in2A$ the same bounded case applies from the outset and there is no repetition at all.

At $j=M-t$ for $1\le t\le U(K)$,
$$
 \rho(j)=K+2-q-\rho(t-1),\qquad \rho(j-1)=K+2-q-\rho(t).
$$
This follows by complementing below $(q+1)P$. Thus (2) is exactly the signed rule with $C=2-q-c$. More explicitly the suffix of $qj=(q+1)P-qt$ has digit sum $Dk-q+1-\rho(t-1)$, and the high prefix has weight $q$. Hence $\rho(j)=Dk+1-\rho(t-1)=K+2-q-\rho(t-1)$, and the same formula with $t$ holds at $j-1$. The signed phase is $2^M\chi$ since $qM\equiv q+1\bmod m$. We have $M-U(K)>P$ for large $k$. The two paths in (1) now have the same signed phase, which lies in $2A$, and the entry magnitudes lie below $W(K)$ by the polynomial bounds. The signed assertion proves (1). All positions used are below $MB+B$.

## 3. Choosing the carry

Put $H=b^h=bP$, $d_0=H-Dh-a$. The integer
$$
 \tau=(d_0-v+1-d)/D
$$
is positive for large $h$ by $q<b$ and the congruence for $v$. With $L$ the base-$b$ repunit of $d-e$ ones, choose
$$
 W=Lb^\tau-1,\qquad V=bW+v,\qquad J=bV .
$$
Then $s(W)+e=d_0-v$ and $s(V)+e=d_0$. The three intervals of width $H^2$ with prefixes $J-1,J,J+1$ have coefficients $a+1-D,a,a-1$, respectively. The ordinary reduction applies. To check its initial bound, first cross $(J-2)H^2$ from below, with overshoot less than $H^2$ by the total digit length bound $d-e+\tau+3+2h$. As $s(J-2)+e=d_0+D-2$, the next overshoot at $(J-1)H^2$ is at most $H+Dh+O(1)$. The shifted residues agree with those in the corresponding local coordinates. Thus the initial range is covered by one artificial representative of each shifted residue in $\mathcal R$ at the prefix $J+1$.

Advance these representatives through all $b(b-v)-1$ intervals up to the prefix $b^2(W+1)$. At prefix $J+bl+u$ the coefficient is $a-l-u\le a-1$, where $0\le l\le D-v$, $0\le u\le D$, starting at $(0,1)$. The ordinary bounded and reverse estimates apply. There are neither repetitions nor skips and positive coordinates remain at most $Dh+o(h)$. To see what happens at each end, take a polynomial number of final rows exceeding the negative peak by a factor of $h$. On these rows a negative input gains $Dh-O(\log h)$, so all old negative portions end and every new negative entry has magnitude $O(\log h)$ and returns in one step. The last output may be negative only by a bounded amount from a last positive input. In that case use the old interval once more at its terminal row, leaving a small nonnegative input in assigned row one of the next interval. The last interval has coefficient $a+v-2D\le0$, so its final output is nonnegative.

After exactly $B_0=(b(b-v)-1)H$ steps the positions are
$$
 Y+x_r,\qquad Y=b^2(W+1)H^2=Lb^{\tau+2}H^2,\qquad
 0\le x_r\le Dk+o(k).
$$
The shifted residues have been permuted by $2^{B_0}$ on $\mathcal R$, and $s(Y)+e=d$. The map on the remaining suffix of width $b^{\tau+2}H^2$ is therefore $T_d$ on the offsets. The whole construction of Section 2 fits inside it. This gives the $|A|$ disjoint pairings, since $A\cap2A$ is empty. The unbounded initial ranges prove the theorem. $\square$

At $b=10$, $a=c=q=2$, $A=\{1,4,7\}$, the choices give the 89 intervals of [DecimalPairs](../../../legacy/base10/DecimalPairs.md). That note supplies the concrete estimates and starting cases independently of this abstract criterion.
