# Passage with a coefficient of one third of the base

**Status.** A hand argument with a finite integer certificate for its local inequalities. The comparison is uniform in the height, the initial phase and the label. It covers all radices beyond the range of the [formal results through ten](../../lean/Classification/ThroughTen.lean). It does not by itself imply the meeting criterion.

Let $b\ge11$ be an integer, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. Use
$$
             A=\lceil b/3\rceil,\qquad I=\max(1,\lfloor b/12\rfloor-2).
$$

**Theorem.** On the increasing integer clock, from any nonnegative input at any $0\le i\le I$, every integer path with
$$
                         x(t+1)\ge F(x(t))+A-s(t)                  \tag{1}
$$
stays nonnegative and reaches each $E=j b^h$, $1\le j<b$, $h\ge1$, by clock $E$. Reaching means attaining or exceeding, and a target already attained at entry counts. A first hit at exactly the deadline of a power $P=b^h$ from an input polynomial in $h$ is impossible for all sufficiently large $h$ on a nonzero label at every exact coefficient $a\le A$.

Thus in particular the first exact growing coefficient on every minimal rotation orbit in [ExactAttainment](ExactAttainment.md) is at most $A$. To exclude a zero lead at a given coefficient, reaching the power from every start is not required. The exclusion concerns paths that do reach it.

For $b\ge1024$ we give a uniform count. For $11\le b<1024$ a single [integer certificate](verify_third_passage.py) checks local bounds on two or three digits. The rest of the proof for that range, including passage at all higher carries, is by inequalities. [TwoDigitPassage](TwoDigitPassage.md) gives a separate proof without a finite check for the coefficient $\lfloor7b/16\rfloor$ at $b\ge64$.

## 1. A stronger count near the end of a digit

Use $b\ge1024$. Keep the scalar count of TwoDigitPassage, Section 1, including the fact that it allows arbitrary extra nonnegative integers. Write $d_{\rm lo}=\lfloor(D-1)/2\rfloor$, $r=\lceil b/4+1\rceil$. The complete digit bounds there use only $r$ and $r'=\lceil b/3+1\rceil$, independently of the sufficient coefficient. We improve the partial digit bound to
$$
  c+m_0\ge A-7\quad\Longrightarrow\quad
  m\ge m_0-5b/72-6,\qquad c+m\ge r                                 \tag{2}
$$
throughout that digit. Here $X=u-c+d+Dm$, $z=u-c-m$, and $0\le d<D$.

A loss is first possible at $u\ge b-d_{\rm lo}+A-7$. The remaining $L=d_{\rm lo}-A+7$ possible input places are at most $b/6+6$. In the first $L_1=\lfloor b/12\rfloor-4$ of these places we have $z<5b/8$. Indeed at the start $z\le b-d_{\rm lo}$, and after $j$ further steps the upper bound on $z$ is $b-d_{\rm lo}+j+\lceil j/2\rceil$ by nonconsecutive losses, up to a first violation. This is below $5b/8$ for $j\le L_1$.

In these places three consecutive inputs cost at most **one net loss**. The only way to lose twice is at the first and third input. At the first loss, $d\ge b-z\ge3b/8$, so the next residue is at least $3b/4$. If there is no gain at the middle input then $\alpha=1$ there by (2) of TwoDigitPassage and $z+d<2b$. The third residue is therefore at least $3b/2-D>D/2$, making a loss impossible. A gain in the middle already pays for one loss. This proves the assertion, also allowing a partial group with at most one loss. The remaining positions have at most one loss in two. For any prefix the net loss is bounded by
$$
     \lceil L_1/3\rceil+\lceil(L-L_1)/2\rceil
                       \le 5b/72+6 .
$$
The nonconsecutive rule stays applicable by first violation since $z\le b-1-A+7+5b/72+6<3b/4$. Finally $19b/72-13\ge b/4+1$ proves (2).

Repeat Sections 2–4 of TwoDigitPassage with $A$ in place of $C$. In the first two descending bounds the initial counts are at least $-3$ and $-4$, and $c+m_0\ge A-5$. Now the quantity $b/32+7$ in the bounds on $-m$ can be replaced by $5b/72+10$, since (2) replaces the partial digit bound. In particular
$$
 A+D(5b/72+10)<0.15 b^2,\qquad 10b/7-5b/72-10>b+3 .
$$
Thus all four peak bounds there and the signed restart hold with unchanged clock lengths. The recovery from $1.15 b^2$ uses $b(D+A-2)>1.15 b^2$, and the large-order recovery uses only the positivity of $A$. At the initial clock $I\le A-1-r$ by rounding, so the initial count argument there applies as well. This proves (1) for this range.

## 2. The local certificate for the remaining range

Now take $11\le b<1024$, $B=b^2$. Define
$$
  S_2(x)=s(x\bmod B)+\lfloor x/B\rfloor,\qquad
  L(x)=\min_{x\le v<B}\{v+S_2(v)\},\qquad
  G(x)=\max_{0\le v\le x}F(v).
$$
Use $L$ for $-B\le x<B$ and $G$ for $0\le x<b^3$. In each row $v=bq+u$, $0\le u<b$, the expression being optimized is
$$
                  (b+1)q+2u-D\lfloor q/b\rfloor .                  \tag{3}
$$
This works on the negative rows for $L$ and below $b^3$ for $G$. Row starts and ends increase with $q$, including at zero. Thus it suffices to compare $x$ with the start of the next row in $L$, or with the end of the preceding row in $G$, omitting the extra candidate if out of range.

The following are the finite tests. They include **all** entry heights in their indicated ranges by the order of the minima and maxima.

* At clock $I$ start $x=0$ and iterate $x'=L(x)+A-s(t)$ until reaching $B$. Require nonnegativity, $x(jb)\ge jb$ at every available positive multiple of $b$ and a hit strictly before $B$. Every earlier allowed start reaches clock $I$ nonnegative if needed since $I<A$. This test suffices up to the first hit of $B$ by (1).
* At clock zero start $x=0$. Before every input at $0\le t\le b$ replace $x$ by $\min(x,0)$. Use the same lower update and require $x\ge-B$ until a hit of $B$ strictly before clock $B$, counting the hit only after clock $b$. This gives the signed restart from **any** nonnegative input at a local clock through $b$. If a trajectory already hit the target there is no further condition on it.
* For a descending clock, test nonnegative portions of $v'\le F(v)-c-s(t)$ from a floor $H$ using the complete word $t=b^l-1,\ldots,0$ with $1\le l\le3$. Iterate the upper update $v'=\max(H,G(v)-c-s(t))$ from $H$ over complete words until the endpoint equals the entry of a word, checking the peak. The initial entries of the words are nondecreasing, so this gives an invariant upper bound at every clock in the word. Any entry up to $H$ at any clock fits, because higher clock digits only reduce the upper bound. A partial final word also fits.

Write $R_c(H)$ for the peak bound obtained in this last test or by the indicated pivot consequence below. The required bounds are
$$
 \begin{aligned}
      V=R_A(4D)&\le B-2,& R_{A-1}(2D)&\le B/2,\\
          R_{A-2}(4D)&\le2B,& R_{A-2}(25D)&\le6B .                 \tag{4}
 \end{aligned}
$$
For the two bounds at $A-2$ when $b\ge64$ check just $R_{A-3}(2D)\le B$ and use the pivot $B$. Indeed $25D<B$ there and any excess over $B$ has coefficient cost at least $A-3$ and fresh height at most $2D$. Finally check that
$$
      z_0=V,\qquad z_{i+1}=G(z_i)-2D-A+1+i                           \tag{5}
$$
first goes negative by clock $b$.

All these inequalities pass. The largest clocks of first ascent, signed restart and (5) are respectively $2228,2825,42$ over the finite range. There are $3037,52,3$ descending certificates of orders one, two and three respectively. Failure to find an invariant in the bounded number of words, or exceeding a specified cap, would fail that choice. At least one word order succeeds for each test. The script also checks (3) against direct prefix and suffix extrema for $11\le b<65$.

## 3. From the finite floors to arbitrary carry orders

Use a descending clock and cost $c$, as in Section 2. We show that from every integer floor $H\ge B$ the peak bounds
$$
                  R_{A-1}(H)\le2bH,\qquad R_A(H)\le 3bH/4          \tag{6}
$$
are valid. For the first bound use the first power $b^l$ strictly above $H$, denoted by $Z$. For the second bound take instead $Z=2b^{l-1}$ if $H<2b^{l-1}$, and $Z=b^l$ otherwise. In the first case of (6) we have $Z\le bH$ and $s(Z)=1$. In the second we have $Z\le bH/2$ and $s(Z)\le2$. In either estimate a fresh crossing enters at height at most $D(l+1)$ above $Z$ and the cost on this excess is at least $A-2$.

If $l=3$, (4) gives excess at most $2B$, which is below $bH/4$. For $4\le l\le24$ use $6B<bH/4$ since $H\ge b^3$. For larger $l$ use the aligned-block induction of [TwoDigitPassage, Section 2](TwoDigitPassage.md). Explicitly put
$$
      j=\lfloor l/2\rfloor,\quad H'=\max(B,D(l+1)),\quad
                  V'=2bH',\qquad m=\lceil\log_b(V'+2)\rceil .
$$
We have $H'<H$, $2m+2\le j$ and $V'+b^jD(l+1)<b^{l-1}\le H$. For the middle inequality use $m\le4+\log_b(l+1)$, hence $m\le5$ at $l=25,26,27$, with $2(4+\log_{11}(l+1))+2\le \lfloor l/2\rfloor$ thereafter. The last inequality follows on dividing by $b^j$ and using $l\ge25$, $b\ge11$.

Any positive prefix on a block of $b^j$ descending clocks raises the effective cost on the excess to at least $A-1$. Apply the first bound of (6) by induction on $H$ to obtain $V'$. An inherited excess at most $V'$ decreases until ending or reaching the new floor on the first $V'+1$ inputs, since their low digit sums are at least $D(j-m)$ and $m$ digits suffice for the excess. The last block with zero prefix can add at most $b^jD(l+1)$ before a proposed violation. Throughout this check $Z+H<b^{l+1}$. This proves both estimates in (6).

Apply the high carry argument of TwoDigitPassage, Section 4, with the present coefficient $A$. At a matched pivot $Y$ of order $k\ge2$ the entering deficit is at most $Dk-A-2$ and follows the descending upper rule up to its matched clock. At that clock a remaining deficit $v=Y-1-x$ obeys, on local inputs $i$ after it,
$$
                   v'\le F(v)+1-Dk-A+s(i).                        \tag{7}
$$
The following bounds also show that the complementary chart is valid up to its first proposed failure.

* For $2\le k\le4$, use $V$ from (4) and then (5). This gives recovery within $b$ steps since $s(i)=i$ on these inputs.
* For $k\ge5$ and $Dk\le B$, use $R_A(B)\le1.5B$ by the pivot $B$ and (4). Here $s(v)\le2D+1$, so the decrease on each of the first $b$ steps while needed is at least $2D+A-2>1.5 b$.
* If $Dk>B$ and $k\le24$, then $k>b$ and the peak is at most $6B$ by (4). Now $s(v)\le2D+5$, and the decrease in (7) is at least $(k-3)D+A-6>6b$.
* If $Dk>B$ and $k\ge25$, use $3bDk/4$ by (6). On this floor $s(v)\le Dk/5$, by $1+\log_b(b^2k)\le k/5$ for $b\ge11$, $k\ge25$. Thus (7) gives a decrease of at least $0.76Dk$.

In the last three cases these lower bounds on the decrease also ensure their respective starting floors are not exceeded after the cut. In the first case (5) itself bounds the deficit during recovery. Its successive nonnegative terms remain below $B$ as checked in the certificate. In each case a nonnegative excess over $Y$ is present by local clock $b$. The signed restart in Section 2 reaches $Y+B$ strictly before its matched clock, because the actual signed digit on negative inputs adds $D(k-2)$ to the order-two digit. Repeat at each new matched pivot until the target is reached. This proves (1) in the remaining range.

## 4. The lead

This part is uniform and admits an [integer proof in Lean](../../lean/Classification/General/InverseHit.lean). For every $b\ge2$, let $P=b^h$ and consider a first hit at the deadline of the exact nonnegative comparison with coefficient $a\le\lceil b/3\rceil$. Suppose the entry at clock $t_0<P$ satisfies $x(t_0)+b<P$. Then necessarily $a=1$ and the overshoot is zero.

Indeed write $x(P)=P+w$, $v_j=P-1-x(P-j)$ and $r=\lfloor b/6\rfloor+2$. Then $v_0=-1-w$ and $v_j\ge0$ for available $j>0$. Complementing the state and clock for $j<r\le b$ gives
$$
             v_{j+1}+s(v_{j+1})=v_j+a+j.
$$
In particular $w+1\le a$. Assume $a\ge2$. We have
$$
       2a+2r\le b+5,\qquad
       2a-2<4(\lfloor b/6\rfloor+1)\le 2^r.
$$
The first inequality follows by bounding the integer left side by $b+16/3$ and the second uses $2^k\ge k+1$.

For every available $j\le r$,
$$
       v_j<b,\qquad
       2^j(j+a-2-v_j)=a-1+w>0 .
$$
At $j=0$ this is immediate. If $j<r$ and one more step is available, then $v_j+a+j\le2a+2j-3\le b$. Hence $v_{j+1}<b$, since $b+s(b)=b+1$, and $2v_{j+1}=v_j+a+j$. This proves the identity by induction. If fewer than $r$ steps are available, the entry has deficit below $b$, contradicting its size. Otherwise $2^r\le a-1+w\le2a-2$, again impossible.

Thus $a=1,w=0$. At the deadline $x(P)-P+a-1=0$, excluding a nonzero stable label. The [positive-lead theorem](../../lean/Classification/General/PositiveLead.lean) applies in particular at every $b\ge3,h\ge2$ for entries at most $h^2$, since $h^2+b<b^h$. The more general entry bound above covers any fixed polynomial for all sufficiently large $h$. $\square$

The numerical coefficient in this note is deliberately separated from the coefficient in [AllLargeBases](../rivers/AllLargeBases.md). A large coefficient can make a passage occur much earlier than the desired bounded rectangle of hits. Passage and a positive lead alone do not control that other end of the lead range.
