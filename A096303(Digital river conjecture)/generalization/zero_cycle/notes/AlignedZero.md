# The zero cycle in every radix

This is a working proof with explicit small-radix checks. It uses the notation and local digit lemmas in [Note 03](../../power_family/papers/DigitalRiversOneAboveAPowerOfTwo.tex). The restriction to a power of two in that note can be removed for one specific class of starts. The current scope of the Lean check is recorded separately in [the handoff](../lean/HANDOFF.md).

## 1. Statement

Write $b\ge2$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$, and $T_e=F+e$ with $e\ge0$. A start is permitted when $x+e>0$.

**Zero-cycle theorem.** All permitted starts satisfying $m\mid x+e$ form one whole class of intersecting $T_e$-orbits.

Indeed $T_e^i(x)+e\equiv 2^i(x+e)\pmod D$. This rules out any meeting between the stated set and its complement. It also suffices to treat the smaller set $D\mid x+e$, by advancing each original input $\alpha$ times. For $b=2,3,5$ use [the classification theorem](../../all_bases/lean/Classification.lean). For $b=4$ use the exact two-class theorem in the same project. We treat $b\ge6$ below.

In particular all decimal rivers from positive multiples of 9 meet the river of 9, and no other positive decimal river meets it. This does not identify the classes lying over $(3,6)$ or $(1,2,4,8,7,5)$ modulo 9.

## 2. Keeping the phase instead of eliminating it

All congruences in the proof are modulo $D$. The essential change in Note 03 is the following table. The phase is an input condition, preserved at every step. There is no waiting period for an arbitrary discrepancy to disappear.

| Update | Phase at input |
|---|---|
| $x'=F(x)-s(i)-c$, index $i$ increasing | $x\equiv i+c+1$ |
| $v'=F(v)+1-s(i)$, index $i$ increasing | $v\equiv i$ |
| $x'=F(x)+c-s(i)$, index $i$ decreasing | $x\equiv i-c-1$ |
| Signed update of Note 03, $K+1\equiv e$ | $y\equiv t-2$ |
| Actual orbit of $T_d$ | $X+d\equiv0$ |

These follow by substitution, since $s(x)\equiv x$. A forward or reverse inequality is used only with an independently established phase. If an upper bound is not itself aligned, one must take the maximum over the permitted residue below it.

For the signed comparison write $U(K)=b^{\lfloor K/(2D)\rfloor}$ and $W(K)=b^{\lfloor K/(5D)\rfloor}$. In the assertion $\mathcal P_e(K)$ restrict the initial values $|y|\le W(K)$ to $y\equiv U(K)-2$. The two updates for $t=U(K),\ldots,1$ are

$$
 y'=\begin{cases}
 F(y)-s(t-1), & y\ge0,\\
 y+K-s(-1-y)-s(t-1+e), & y<0 .
 \end{cases}
$$

In the first two descents, $N=b^k$, $K=N-2$, $e=0$. When $t=2N-i$, the coordinate $v=N-1-y$ has phase $i$. In the next word $t=N-i$, $w=N-1-y$ has phase $i+1$. At $t=N/b+u$ the coordinate $z=y-N$ has phase $u-2$. Thus the smaller signed word is invoked with the required phase, even when the path has just changed sign.

In the subsequent descents put $T=DN$ and take $(K,e)=(T-1,0)$ or $(T,1)$. At $t=(2b-1)N-i$ and $t=bN-i$, the phase of $v=T-1-y$ is $i$. For $t=N-i$ the same coordinate has phase $i+D$, as required for extra cost $D-1$. At $t=DN/b+u$, $z=y-T$ has phase $u-2$. The nonnegative excess over $T$ has the reverse phase at coefficient $D$.

For the physical construction, the local drift is $d=A-Dh-2$ with $A=b^h$. In the three intervals of width $A^2$ the effective drifts are $c+\epsilon$ for $c=A-Dh-1$ and $\epsilon=D-1,0,1$ in order. At the actual location with row coordinate $qA+y$, we have $q+y+\epsilon\equiv0$. It follows that $v=A-1-y$ at $i=q$, or $v=-1-y$ at $i=q-1$, has phase $i+\epsilon$. In interval one the translated variable $v-(D-1)A/b$ has phase $i$. In interval two all nonnegative entries at $0\le i\le2$ satisfy $v\ge i$, since $i<D$. In particular the unaligned exceptional entry $(1,0)$ cannot occur. In interval three $y\equiv-1-q\equiv t-2$ for $t=A-q$.

A row change, a first crossing and a restart all refer to an actual position, so these congruences hold there too. Finally, for the outer prefix $R$ of digit sum $d-e$, a crossing at $R b^L+u$ satisfies $u+d\equiv0$ because $R b^L\equiv d-e$. This checks the phase hypotheses at every use of the construction.

## 3. The last gap for general $D\ge16$

Put $M=b^2$, $B=b^3$. In Note 03 take $k_0=\lfloor D/4\rfloor+3$, $p=k_0+3$, $P=b^p$, $H_1=(2k_0+2)D$, and $\Delta=(D(p-1)+1)(M+2b)$. The earlier comparisons there use only $D\ge16$ once the phases in Section 2 are imposed. The lower bound $k_1=(b^{k_0}-1)/D\ge 2^{D+5}+3$ suffices at the first two-word descent. Indeed $k_1\ge b^{k_0-1}$ and $4(k_0-1)\ge D+5$. The extra margin follows from $b\ge17$.

We give the rounding details for the only group estimate requiring a change. In the notation of Note 03, Section 5, $y=P-1-v$, $L=2b+5$ and $Y_m=mB-L$. Here $m$ indexes levels locally and does not denote the odd part of $D$. The levels persist as proved there. In a block $u=qB+eM+t$, a lower bound $h$ on $s(y)$ at nonnegative inputs gives a group gain of at least

$$
 (M-1)(J+1/2)-1,\qquad J=\lfloor D/2\rfloor-2-q-e+h\ge0.
$$

This follows from the same count of pairs of digits. Rounding $D/2$ down weakens the estimate. For a nonnegative phase lower bound $h>0$ we only use the claim at levels where the input cannot be negative.

For $D\ge32$ write $D=32u+2z+r$, $u\ge1$, $0\le z\le15$, $r\in\{0,1\}$. For the last four blocks $q=3,2,1,0$ use successive levels

$$
 0,\quad 2u,\quad 5u,\quad 10u,\quad \lfloor D/4\rfloor+6 .
$$

At level $m$, before reaching $Y_b$ the digit sum at nonnegative inputs is at least $m$. Sum the last $n=\lfloor D/2\rfloor-1-q+m$ groups, so $J$ runs from zero to $n-1$. The gain is at least $(M-1)n^2/2-n\ge31Mn^2/64$. The successive values of $n$ are bounded below by $au+z$ for $a=12,15,19,25$. We have $b\le34u+2z$. For the first three jumps $w=2u,3u,5u$, the inequality

$$
 31(au+z)^2\ge64(34u+2z)w
$$

has nonnegative coefficients after subtraction. For the last jump $w\le4u+z/2$, the difference is at least $10671u^2-50uz-33z^2>0$ by $z\le15u$. Hence each level is reached. The final level exceeds $\Delta$ since $b=D+1$ and $\lfloor D/4\rfloor+5<D-1$.

For $16\le D<32$ the same calculation can be sharpened using the second digit. At a group input with guaranteed lower bound $y_0$, put $m=\lfloor(y_0+L)/B\rfloor$, $a=\max(0,\lfloor(y_0-mB)/M\rfloor)$, and use $h=m+a$ in $J$. At $m\ge D$ keep the level. At $J<0$ keep only $Y_m$. Otherwise the output lower bound is

$$
 \min\{Y_{m+1},\,y_0+(M-1)J+\lfloor(M-1)/2\rfloor-1\}.
$$

For $a=0$ this is the preceding argument. For $a>0$ use $R=mB+aM$. During excursions below $R$, the deficit $R-1-y$ is injected at most at $D+\lfloor D/2\rfloor-2$ and has extra cost at least $\lceil D/2\rceil$. The bound $D+\lfloor D/2\rfloor$ is preserved, by splitting the deficit at $b$. Therefore $y>R-M$ and $s(y)\ge m+a$ up to the next level, as required. The short calculation starts at $-L$ and takes just $4b$ groups. The first verifier below also checks these radices by an independent finer subdivision.

## 4. Small radices

The following uniform estimates work for $6\le b\le32$. For $b\ge17$ they give an alternative check of the previous argument. They replace the small constants in Note 03. They do not limit the size or duration of the two original orbits.

Use $H=28D$, $M=b^2$, $B=b^3$, $U=B+M+b$ and the following parameters. In this section the letter $U$ without an argument is a height bound.

| Radix | $k_0$ | $p$ | $T$ | $\Delta$ | Length of terminal check |
|---|---:|---:|---:|---:|---:|
| $6$ | 5 | 6 | 40 | 930 | $2B$ |
| $7,\ldots,16$ | 6 | 9 | $M+2b$ | $(D(p-1)+1)T$ | $4B$ |
| $17,\ldots,32$ | 12 | 15 | $M+2b$ | $(D(p-1)+1)T$ | $4B$ |

Both programs in this directory are stand-alone checks. [verify.py](verify.py) propagates bounds and image sets. [crosscheck.py](crosscheck.py) uses backward bounds, direct digit floor sums and a second grouping for the carry inequalities. It also recomputes the signed seed by following individual starting states to their common endpoint. Run both with Python 3.10 or later and assertions enabled. Each accepts a list of bases, for example `python verify.py 6 10`. With no arguments they test all 27 radices.

### 4.1. Forward comparisons

At index $i$ use only inputs $x\equiv i+1-c$ in the comparison $x'\le F(x)+c-s(i)$. At strict lag for $c=1$, also impose $x\le i-D$. Fresh entries are allowed at every time in the prescribed range. The following bounded words of length $B$, or the indicated suffix, are the numerical inputs.

| $c$ | Start index | Initial ceiling | Fresh entries | Extra condition | Peak | Output at $B$ |
|---:|---:|---:|---:|---|---:|---:|
| 0 | 0 | $H$ | $H$ | none | $\le U$ | $\le B+1$ |
| 1 | 0 | $H$ | $H$ | strict lag | $\le U$ | $\le H$ |
| 1 | $T$ | $Dp$ | $Dp$ | none | $\le U$ | $\le H$ |
| $-D$ | 0 | $U$ | $H$ | none | $<2B$ | $\le H$ |
| $1-D$ | 0 | $U$ | $H$ | none | $<2B$ | $\le H$ |

For $c=0$ first use the first row. The arguments from $B$ to $B+M$ and from there to $b^4$ in Note 03, Lemma 2, apply as written. They only require $H<B$ and the ceiling $B+1$ at $B$. In particular the ceiling $U$ holds until the last $B$ clocks. In each of the two $c=1$ cases use its own row up to $B$, then subtract $B$ from the clock. This converts the update to $c=0$ with exactly the right phase. The last $B$ clocks of the full word of length $b^4$ have coefficients $-D$ and $1-D$ respectively and give the return to $H$.

Any coefficient $-c$ with $c\ge0$ is also allowed in the first assertion. For $c<3D$ translate $i$ to $i+c$, using $s(i+c)\le s(i)+c$. This preserves the phase. For the remaining $c$ steps the net cost is at least $4D+1$, so the endpoint bound persists. For $c\ge3D$ every input below the floor remains below it. Concatenating blocks proves the return at all longer powers. For the diagonal $c=1$, higher prefix costs are at least 1, giving the same continuation.

For any integer $r\ge3$ the aligned forward comparison with a nonpositive coefficient and floor $b^r$ has peak $b^{3r}$ or less, and returns by every $b^n$ with $n\ge6r+1$. To see this take $a=3r-1$ and use the pivot $b^a$. For $3\le r\le8$ the initial $b^4$ steps cannot reach it since $b^r+Da b^4<b^a$. Then write $i=db^j+t$ with $j\ge4$, $1\le d\le D$. The excess over the pivot has an additional cost $d-1$ and receives inputs at most $Da\le H$. Use the preceding small bound. For $r\ge9$ take
$$
 r'=\max(3,\lceil\log_b(Da)\rceil),\qquad J=a-\lceil\log_b(2Da)\rceil .
$$
Now $r'<r$, $J\ge6r'+1$ and $b^r+Da b^J<b^a$. The middle inequality follows directly at $r=9$, and from $3r-3-\log_6(6r)\ge13+6\log_6(3r)$ at $r\ge10$. Apply induction to the excess from time $b^J$. In both ranges, the last $b^{3r}$ costs before $b^n$ are at least $D(n-3r)>3Dr$, proving return. This also proves the usual late-entry assertion for the diagonal after its first nonzero clock prefix.

### 4.2. Reverse comparisons

Use $A_c(X)$ and $R_c(X)$ from Section 3 of Note 03 for aligned and unrestricted runs respectively. We need
$$
 A_1(M)\le2M+2D,\qquad A_1(2M)\le2B .
$$
In the first case the initial ceiling is $M+4D-3$ and the word length is $M$, in the second the ceiling is $4M$ and the length is $B$. From each initial ceiling the programs check that coefficient zero preserves that ceiling throughout, with fresh restarts at the indicated floor. They also check the stated peak at coefficient 1.

For a coefficient $-c<0$ translate the decreasing index to $i+c$ for the part lying below the word length $b^n$. On any preceding steps the net cost is at least $Dn+1$, since $s(i)=Dn-s(b^n-1-i)$ and $b^n-1-i<c$. The digit sum below the initial ceiling is at most $Dn$. Thus a full shifted comparison can begin at the initial ceiling, while a truncated first comparison can enter at the floor. Every nonfinal block has nonpositive effective coefficient. This proves both bounds at arbitrary depth.

In the coefficient argument of Note 03, $A_1(b^r)\le b^{6r}$ still holds for $r\ge2$. For $r\ge3$ the excess over $b^r$ for coefficient at most 0 is bounded by $A_1(Dr)$. If $Dr\le2M$, use $2B$ and the exponent $r+1$ for the sum. If $Dr>2M$, then $r\ge15$ and $6\lceil\log_b(Dr)\rceil\le r+3$. This is direct for $15\le r\le18$ and follows from $6(2+\log_6 r)\le r+3$ thereafter. By induction use exponent $r+4$ for the sum. Raising the coefficient once gives the required exponent $6r$ in either case.

Starting with exponent 16 at floor $M$ and coefficient 1 and doubling the exponent $D+1$ times gives $A_{D+2}(M)\le b^{2^{D+5}}$. In the unrestricted argument of Note 03 one may replace $4\le\sqrt b$ by $4\le b$. For $Y\ge b^2$, $r=\lceil\log_b Y\rceil$ one has $\max(8,r)4^{Dr+2D+1}\le b^{r+Dr+2D+1}\le Y^{6D}$. For $\ell\ge b^3$ the inequality $(D(\ell+2))^{6D}\le b^{\ell-1}/(40D)$ follows by taking logarithms at $b^3$ and then increasing $\ell$. At the initial point use $D(b^3+2)<b^4$ and $24D+\log_b(40D)<b^3-1$. This supplies $R_{2D}(X)\le b^{X/(20D)}$ for $X\ge b^{b^3}$.

### 4.3. Crossing a digit boundary

At a checkpoint use $C,i=C-u,v_i=C+z$ and highest differing position $k$ as in the diagonal-return lemma of Note 03. Write $r=C-v$. The alignment $u+z\equiv0$ forces $k\ge3$ on a loss. At $k=3$ the discrepancy is at most $2D$ at $C$ and recovery takes at most two steps.

For $k\ge4$, while lag persists to the left of $C$, an aligned input has $r\equiv u$ and gives $r'=F(r-1)-s(u-1)$. The first loss injects at most $Dk-2-s(u-1)$ and can only occur with $u\le Dk$. For $Dk<B$ the verifiers bound $r$ on groups $l\le k\le h$ by allowing an injection from $Dh$ at every step. The peak is below $b^l$. If this peak is $R$ and $S=\max_{0\le v<R}s(v)$, then with
$$
 w_j=(r_{C+j}+j)/D,\qquad 0\le j\le D-2,
$$
the quotient decreases by at least $l-\lfloor(S+D-1)/D\rfloor$ until recovery. This uses the integrality of $(s(r-1)+j+1)/D$. The final comparison bound on $r_C$ divided by $D$, rounded down, is at most $D-1$ times this positive decrement. This proves recovery within $D-1$ steps. The same bound on digit sums remains valid as $r$ decreases before recovery.

For $Dk\ge B$ put $p'=\lfloor\log_b(Dk)\rfloor\ge3$, $Q=b^{p'}$. We have $A_1(D(p'+1))\le Q$. For $p'=3$ use $A_1(M)$, and for larger $p'$ with $D(p'+1)\le2M$ use $A_1(2M)$. Otherwise $p'\ge14$. Up to $p'=22$ use the pivot $B$ and $A_2(M)\le b^{10}$, the latter from one coefficient raise with exponent 3. For $p'\ge23$ use $6(2+\log_6(p'+1))\le p'$.

Thus, for the aligned variable $r-1$ and coefficient $-1$, the pivot $2Q$ when $Dk\le2Q$ gives $r\le3Q+1$, and the pivot $bQ$ otherwise gives $r\le(b+1)Q+1$. These bounds are below $b^k$. The initial quotient is at most $(b+1)k/2+1$. Before recovery it drops by at least $k-p'-2$ on every step. Indeed $r-1<b^{p'+2}$. We have
$$
 \frac{b+1}{2}k+1 \le (b-2)(k-p'-2)
$$
since $k>b^{p'-1}$ and, at $b=6,p'=3$, $k\ge44$. The inequality at $p'=3$ for $b\ge7$ follows from $k>b^2$, and thereafter the exponential lower bound on $k$ suffices. This closes the checkpoint argument for all aligned starts.

### 4.4. From a strict lag to the fixed pivot

For the cap at nonzero prefixes with no zero digits use the same block argument as in Note 03. Let $N=b^n$. At depths $5\le n\le28$ subtract the starting pivot. While nonnegative, the excess follows the aligned diagonal strictly below its local clock. Every entry is at most $Dn\le H$. Thus the endpoint excess is at most $H$. In particular it is below $N-N/(2b)$. At $n\ge29$ use the same induction pivot as in Note 03. Its first crossing has local clock at least $N/(2b^2(Dn+1))$. For $29\le n\le43$, $Dn\le b^3$ and this delay exceeds $b^{19}$. For $n\ge44$ take $r=\lceil\log_b(Dn)\rceil$, increased to 3 if necessary. Then $n\ge16+7\log_6 n+\log_6 2$ yields a delay at least $b^{6r+1}$. The excess has peak at most $b^{3r}<N/(2b)$ by the aligned forward lemma.

Set $P=b^p$ with $p$ from the small-radix table. A strictly lagging run with arbitrary start at most $3(b^{k_0}-1)$ ends at most at $P-\Delta$ at clock $P$. Indeed on the final $b^5$ clocks subtract the pivot $P-b^5$. A new start is below this pivot, and any crossing excess is at most $5D$. At the endpoint the excess is therefore at most $H$. The numerical inequalities $3(b^{k_0}-1)\le P-b^5$ and $\Delta+H\le b^5$ are included in the first verifier.

Suppose now that this gap holds at $b^j$, $j\ge p$. Until $P$ is crossed at $b^j+t$, put $y=P-1-v$. Then $y\equiv -1-t$ so
$$
 v'-v=Dp-s(y)-s(t)\le Dp-(D-1)-D\lfloor s(t)/D\rfloor .
$$
In base six the sum of the 40 displayed nonnegative bounds is 930. In the other bases the coarser bound $Dp-D+1$ suffices. Hence the first crossing is at local time at least $T$. On $i=d b^j+t$ the nonnegative excess $w=v-P$ satisfies $w'=F(w)+2-d-s(t)$, with entries at most $Dp$. Apply the late version of the diagonal bound for $d=1$ and the nonpositive coefficient bound for $2\le d\le D$. This keeps $v\le P+2B$ up to the next power. All translations are valid since $2B<P$.

For the last two or four blocks of length $B$, write $u=b^{j+1}-1-i$. Now $y=P-1-v\equiv u$ and $y\ge-2B-1$. The gain is increasing in $j$ at fixed $u,y$, so the following lower update at $j=p$ suffices.
$$
 y'\ge
 \begin{cases}
  y+D(p+1)-2-s(-1-y)-s(u),& y<0,\\
  F(y)+D-1-s(u),& y\ge0.
 \end{cases}
$$
The verifier takes the minimum over the permitted residue at every step. The negative part is finite. For nonnegative arguments $x$ it stops when $x+D-1$ cannot improve the minimum before charging $s(u)$. The resulting endpoint is at least $\Delta$ in all cases. For a new start during this short terminal part use the bound $3(b^{k_0}-1)+\mathrm{length}\cdot(Dp+1)<P-\Delta$ instead. This proves the fixed gap at every clock power at least $P$.

### 4.5. Completing the signed and physical arguments

Use the same two intermediate exponents $k_{i+1}=(b^{k_i}-1)/D$ for $i=0,1$. With $N=b^{k_i}$ the new large parameter is $N-2$. On the first transition the nonnegative excess $z=y-N$ is bounded by $A_1(M)\le2M+2D$ since $Dk_0\le M$. In the word $t=2N-i$ entries into the interior have size at most $(2k_0+3)D\le H$ by the reset formula and $Dk_0\le M$. The last uninterrupted interior run at its endpoint is strictly lagging, since a checkpoint would force upper exit. Thus its final value is at most $H$. An endpoint outside the interior is handled exactly as in Note 03, with $y=-1$ or $z\ge0$. While processing $t=N-i$, use the aligned forward bound for $-1-z$ with floor $H$.

At $t=N/b+u$ for $u=B,\ldots,1$, the parameter becomes $Dk_0-1$ in the state $z$. At $u=B$ the full input range is covered by $-2B\le z\le2M+2D$ with $z\equiv-1$. Both verifiers establish coalescence on this finite word. For example the 103 base-six inputs agree at $u=130$ with value $-2$. The 247 base-ten inputs agree at $u=884$ with value 9. No coalescence statement for a new radix is used in obtaining this input bound.

On the second transition use the fixed-pivot estimate of Section 4.4 with allowed entry $3Dk_1$. For the following forward word, floor $b^p$ gives peak $b^{3p}$. Both that bound plus 1 and the positive bound $b^{6\lceil\log_b(Dk_1)\rceil}$ lie below $W(Dk_1-1)$. Here $k_1\ge1555$ and $\lceil\log_b(Dk_1)\rceil=k_0$. The copy now begins at $u=U(Dk_1-1)$. It applies to the phase of the first transition.

For the remaining two-word descents, $Dk_0+2D+1\le M$ and $k_1\ge2^{D+5}+3$. The pivot argument at $b^{k_1}$ and then $b^{k_0}$ in Section 8 of Note 03 gives
$$
 A_D(Dk_2+2D)\le Dk_2+Dk_1+2+b^{2^{D+5}}<Dk_2+k_2/2 .
$$
Use the large unrestricted estimate from Section 4.2 at higher scales. The rest of Sections 8 and 9 of Note 03 applies with the phases of Section 2 of this note. The three-power forward bounds above are stronger than the four-power bounds needed there, and all uses at high scales have floor exponent at least 3. The initial signed reduction applies from the first large parameter, since $b^{k_0}-2\ge100D-1$. No estimate at the original tiny parameter is assumed except the explicitly checked word.

This gives arbitrarily large common-point regions for the aligned starts and proves the asserted zero class.

## 5. What the theorem settles

For a pair with one shifted start in the zero cycle, divisibility by $m$ decides meeting completely. In particular, an unbounded search for intersection is unnecessary for those inputs. A different doubling cycle may in principle support several classes. None of the estimates above deduces its uniqueness. At a nonzero phase the displacement need not be a positive multiple of $D$ after a loss, so the quotient argument in Section 4.3 is no longer available.
