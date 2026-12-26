# One drift for an interval of size $J^{1-o(1)}$

Let $b\ge2$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$ and $T_d(x)=F(x)+d$. Write $\nu_b(n)$ for the number of trailing zero digits of a positive integer. All step counts below refer to ordinary iterates.

**Theorem.** Fix $2/3<\beta<1$ and $0<\delta<(\beta-2/3)/50$. For every sufficiently large integer $J$, put
$$
 T=\lfloor\log_b J\rfloor,\quad t=\lfloor T^\beta\rfloor,\quad
 L=\lceil T^\delta\rceil,\quad X=b^{T-14t}.
$$
In any prescribed residue class modulo $D$ there exist a single integer
$$
 J\le d<J+4J b^{-L}
$$
and a clock $n_*$ with $b^{T-6t}\le n_*\le b^{T-t}$ as follows. Take all integer pairs $(k,x)$ with
$$
 0\le k\le b^t,\qquad x\ge0,\qquad |x-kd|\le X .
$$
Simultaneously for every two such pairs,
$$
 T_d^{\,n_*-k}(x)=T_d^{\,n_*-k'}(x')
 \quad\Longleftrightarrow\quad
 2^{n_*-k}(x+d)\equiv 2^{n_*-k'}(x'+d)\pmod m . \tag{1}
$$
In particular one common time works on $[0,X]$, and for two different windows the lag on a matching pair is $k'-k$. The choice of drift is independent of the starts.

The width on the initial interval is $J^{1-o(1)}$, improving the fixed exponent of [PowerDrift](PowerDrift.md). [LinearWindows](LinearWindows.md) obtains linear width by using two local drifts on a river with a chosen prefix. Here there is only one local drift, starting at zero. The width is still $o(J)$. The proof gives no coverage of the whole interval of possible entrances of length about $d$ and does not settle the unrestricted conjecture.

## 1. The multiplier and the sign convention

Use the following integers:
$$
 r=T-L-t,\quad P=b^r,\quad
 p=\lceil J/b^{r+t}\rceil+1,\quad g=\lfloor t/3\rfloor .
$$
Thus $b^L\le p\le b^{L+1}+2$. Choose $K$ the largest even positive integer with $n=Kt+g\le r-t$. In particular $r-3t<n\le r-t$ and $K=O(T^{1-\beta})$.

We will construct an integer $W$ prime to $b$, of at most $L^{46}$ digits, and a parameter $C_0$ with $0\le C_0\le L^{16}$. Put
$$
 Z=p b^t+W,\quad v=b^g W^K,\qquad
 I=\frac{p^K b^n-v}{Z}.
$$
This is integral since $(p b^t)^K\equiv W^K\bmod Z$. The digit length of $W^K$ is $O(T^{1-\beta}L^{46})=o(\sqrt t)$ by the restriction on $\delta$. In particular $v<b^{t/2}$. Set
$$
 C=Dn+s(p^K-1)-s(W^K)-C_0,\qquad d=PZ-C . \tag{2}
$$
Then $C=Dn+o(\sqrt t)$, $Dr-C\ge Dt/2$ eventually and $J\le d<J+4J b^{-L}$. Indeed the leading multiple $p b^{r+t}$ lies between $J+b^{r+t}$ and $J+2 b^{r+t}$ and $0<PW-C<b^{r+t}$. Also
$$
 \log_b I=n-t+(K-1)\log_b p+o(1),
 \qquad K\log_b p=o(\sqrt t).
$$
Thus the time bounds of the theorem hold even if we subtract any polynomial in $T$ from $I$.

Write a position at assigned clock $i$ as $iPZ+y$. The map $T_d$ advances the assigned clock by one and uses
$$
 \begin{aligned}
 h_i&=s(iZ)-C,\\
 y'&=F(y)+h_i &&(0\le y<P),\\
 y'&=y+Dr-1+D\nu_b(iZ)-s(-1-y)+h_i &&(-P\le y<0).
 \end{aligned} \tag{3}
$$
A negative input requires $i>0$. In depth $z=-1-y$ the second update reads
$$
 z'=F(z)+C-Dr-s(iZ-1). \tag{4}
$$
When the sign changes, the new magnitude is $O_b(T)$ throughout $0\le i<I$, since $iZ<p^K b^n$. Until the end of the proof we use these charts up to a possible first failure.

**The last clocks.** Put $j=I-i$. For $1\le j\le b^{\lfloor t/4\rfloor}$ we have
$$
 s((I-j)Z)=s(p^K-1)+Dn-s(W^K)-s(jp)-s(jW-1). \tag{5}
$$
In fact the integer complemented in the last $n$ digits is
$$
 v+jZ-1=b^g W^K+(jW-1)+jp b^t .
$$
The three fields are disjoint, as $jW<b^g$ and $v<b^{t/2}$. The subtraction of one belongs to the **low** field. Putting it on $v$ and adding $jW$ without a carry would be incorrect. Since $W$ is prime to $b$, $s(jW-1)=s(jW)-1+D\nu_b(j)$. Hence
$$
 h_{I-j}=C_0-s(j-1)-\big(s(jp)-s(j)+s(jW)\big). \tag{6}
$$
In using an upper bound without splitting $W$, the alternative expression $C_0-s(jp)-s(jW-1)$ will be useful.

## 2. Entering a narrow signed interval

All allowed initial pairs have $|y_k|\le X+b^t C<b^{T-13t}$. We show that each trajectory changes sign or has already entered $[-H,H]$ by the output of the last input with $iZ\le b^{n-1}$, where $H=100D(T+1)$ suffices. We then control later positive runs separately.

Put $a=T-13t$ and $q_0=\lceil\log_b Z\rceil\le t+L+3$. For a nonnegative start use $w=b^a-1-y$ on successive inputs $i=k+u$. Until the first sign change,
$$
 w'=F(w)+C-Da-s((k+u)Z)
 \ \ge\ F(w)+C-Da-s(kZ)-s(uZ).
$$
Here $s(kZ)\le D(2t+L+4)$, so $C-Da-s(kZ)\ge Dq_0+A_a$ for the increasing-clock constant of [GrowingStride, Section 1](../comparison/GrowingStride.md). That result ensures nonnegativity of $w$ and a hit of $b^a$ while $uZ<b^{a+q_0}$, including the last output. The hit is a sign change, and the clock fits by $kZ+b^{a+q_0}+Z<b^{n-1}$.

On an initially negative run, (4) keeps $z$ below $b^{a+1}$. Indeed fresh excess above $b^a$ is at most $Da$, and a continuing excess $x=z-b^a$ obeys $x'\le F(x)+1+C-Dr$. The interval up to $Da$ is preserved since $Dr-C\gg_b t\gg_b\log T$. To force a switch, use the clocks $iZ$ just before or at $b^{n-1}$. Put $u=b^{n-1}-iZ$. For $w=b^{a+1}-1-z$,
$$
 w'=F(w)+D(r-a-1)-C+D(n-1)-s(u).
$$
Apply [SquareRootReturn, Sections 1–3](../comparison/SquareRootReturn.md) with stride $Z$ and target exponent $a+1$. Its explicit formulas, with $q_0$ in place of the digit length of the stride, give required clock exponent $a+1+q_0+O_b(\sqrt{T\log T})<n-1$ and coefficient $Dq_0+O_b(\sqrt{T\log T})$. The tree used there is independent of the stride. The coefficient here is larger, and all the required $u$ in the relevant residue class occur after the starting clock. Staying negative would keep $w$ nonnegative and below the target on the entire descending list, a contradiction.

After a first switch any subsequent negative run stays within $[-H,0)$ by (4) and $s(z)\ll_b\log T$ there. This argument also applies immediately for a start in $[-H,0)$. Each new positive run starts below $H$.

## 3. Keeping the offsets small before the last clocks

Let $l_0=\lceil K\log_b p\rceil$. With $u_i=\lfloor(b^{n+l_0}-1-iZ)/b^t\rfloor$, complementation gives
$$
 h_i\le D(n+l_0)-C-s(u_i),\qquad D(n+l_0)-C=o(\sqrt t).
$$
The $u_i$ decrease by $p$ or $p+1$. Divide their range into aligned blocks of length $b^f$, $f=\lfloor t/8\rfloor$. On each such block the step is $p+1$ at most once, since $u_i=b^{n+l_0-t}-1-ip-\lfloor iW/b^t\rfloor$ and $b^f W<b^t$. The bound of [GrowingStride, Sections 2–3](../comparison/GrowingStride.md) from floor $H$ therefore gives peak at most $b^{o(t)}$ for a positive run on one block, including a partial block. The extra coefficient one covers a skipped unit, and $\log_b p=O(L)=o(\sqrt t)$.

For clarity, this estimate can be used across **arbitrarily many** blocks. Entering a new block from the preceding one, the first low clock is within $p+1$ of its top. During the next $b^{\lfloor f/3\rfloor}$ steps the cost $s(u_i)$ is at least $Df/2-O_b(1)$ by complementation. An inherited positive state up to the preceding peak therefore decreases by at least one per step until below $H$. A full block has enough steps, and a truncated final one cannot increase the peak before that return. From the return on, the same single-block bound applies. Sign changes cause no problem by Section 2. This proves the uniform peak $b^{o(t)}$ from the first switch onward and justifies (3).

Use the abbreviations
$$
 G=L^5,\qquad E=L^{35},\qquad f_0=\lfloor t/4\rfloor .
$$
Eventually $G<E<f_0$. The following observation will be used twice on the decreasing list of $j$'s. If $h_{I-j}\le A-s(jp)$ from $j=b^f$ down to a lower cut, a positive offset of size at most $b^{o(f)}$ at the upper cut returns below $H$ or switches sign within $1+b^{\lfloor f/3\rfloor}$ steps, provided $A_++\log p+\log H=o(f)$ and these steps fit. The first step can increase it by only $o(f)$, and for $j=b^f-z$ with $1\le z\le b^{\lfloor f/3\rfloor}$ the cost is at least $Df/2-O_b(1)$. After the return, the reverse bound of GrowingStride with stride $p$ applies. If initially negative, start the bound at the first switch.

By (5) the observation applies at $f=f_0$ with $A=C_0\le L^{16}$. At $j=b^E$ the resulting positive peak is at most $b^{O_b(L^{32})}=b^{o(E)}$. The construction below ensures that
$$
 h_{I-j}\le L^2-s(jp)\qquad(1\le j\le b^E). \tag{7}
$$
Using the observation again at $f=E$, we obtain at $j=b^G$ the upper bound $b^{O_b(L^4)}=b^{o(G)}$. Neither estimate presupposes uniformity in a growing stride in any fixed-stride result.

## 4. Two elementary digit devices

We first describe how to force a high cost for an interval of multipliers, and how to reverse its sign when working below a specified cutoff.

For $a,\ell\ge1$ write
$$
 g_{a,\ell}(j)=s\big(ja(b^\ell-1)\big)-D\ell \qquad(j\ge1).
$$
This is always nonnegative. Indeed a positive multiple of $b^\ell-1$ can be reduced by replacing $x=q b^\ell+w$ by $q+w$ until $1\le x<b^\ell$, without increasing its digit sum. The final positive multiple is $b^\ell-1$. The case $b^\ell=2$ follows by the same reduction. If $1\le ja\le b^\ell$ the cost is zero by complementation.

Given an integer $J_0\ge2$ choose $\ell$ so that $b^\ell>2b^2J_0^2$, and $a\equiv1\bmod b$ with
$$
 b^\ell/J_0<a<b^\ell/(J_0-1).
$$
The interval has length greater than $b$, so this is possible. For $J_0\le j<bJ_0$ we have $b^\ell<ja<b^{\ell+1}$ if $a$ is the **least** such choice, since $a\le b^\ell/J_0+b$. For $ja=q b^\ell+w$, $0<w<b^\ell$, we have
$$
 g_{a,\ell}(j)=s(ja-1-q)+s(q)-s(ja-1). \tag{8}
$$
This is $D$ times the number of carries when adding back $q$. If $j\equiv1\bmod b$, the units digit of $ja-1$ is zero, $1\le q<b$, and $w\ne0$. Thus $g_{a,\ell}(j)\ge D$. For $b^\ell<ja<2 b^\ell$ the exact cost is $D\nu_b(ja-1)$.

For any positive integer $V$ of digit length $O(L)$ we can contribute $C_V-s(jV)$ to a digit sum for every $1\le j<2N$, where $N$ below is polynomial in $T$. Take a power $b^a>2N$ and choose $c=O(L)$ so large that $jV b^a+j-1<b^c$ throughout. Then
$$
 \widehat V=b^c-1-Vb^a,\qquad
 s(j\widehat V)=Dc-s(jV).
$$
Indeed the high part of $j\widehat V$ is $j-1$, and the low part complements $jVb^a+j-1$. This is the device of [WindowChange](WindowChange.md). In particular we can subtract $g_{a,\ell}$ up to this cutoff, paying a fixed baseline.

## 5. The list of digits of $W$

All the choices here are made before running the river. We specify their effect first and then justify the choice of the few adjustable terms in Section 7. Set
$$
 l=\lceil 4\log_b T\rceil,\qquad N=b^l,\qquad
 M=N/b^4,\qquad B=b^{30}M,\qquad S=\lfloor M/l^3\rfloor,\qquad J_0=N+M+1,\quad J_1=J_0+S .
$$
Thus $J_1<2N$ for large $T$. In Section 4 take $\ell=O(l)$ for $J_0$, and let $g_*(j)=g_{a,\ell}(j)$ be the cost there. On the interval $J_0\le j<J_1$ we have $b^\ell<ja<2b^\ell$. Consequently
$$
 D\lfloor S/b\rfloor \le V_*:=\sum_{j=J_0}^{J_1-1}g_*(j)\le O_b(l S). \tag{9}
$$
The lower bound uses the inputs $j\equiv1\bmod b$.

Fix $0\le h<D$ for now. Choose a small constant $\eta>0$ depending only on $b$ as in Section 6. Take
$$
 A=\left\lceil(B+\eta M)/V_*\right\rceil=O_b(l^3).
$$
We want
$$
 h_{I-j}=h+s(N)-s(j-1)+A g_*(j)+D d_j
 \quad (1\le j<J_1), \tag{10}
$$
where $s(N)=1$. The integers $d_j$ vanish except at selected $j=N+u$ with $1\le u\le 2l^3$, $b\nmid u$. There we allow $|d_j|\le l^{100}$. All these choices are independent.

Here is the construction. A slot of value $V$ contributes $s(jV)$ when the products fit in disjoint digit fields. Use the following initial list.

* Put 1 first and then $\widehat p$. These cancel $s(jp)-s(j)$ in (6) apart from a constant.
* Use $A$ copies of the complement of $a(b^\ell-1)$ to produce $-A g_*(j)$ in $s(jW)$, apart from a constant.
* For each adjustable $j$ use the two integers $W_j^+,W_j^-$ of [MultipleSums, Section 1](MultipleSums.md) at cutoff $2N$. For multipliers $1\le j'<2N$ the difference $s(j'W_j^+)-s(j'W_j^-)$ is exactly $D$ at $j'=j$ and zero elsewhere, since $j>N$ has no proper multiple in this range. A pair of slots $W_j^-,\widehat{W_j^-}$ has constant sum. Replacing its first slot by $W_j^+$ adds this difference, and replacing its second by $\widehat{W_j^+}$ subtracts it. Use the same $c$ for the two complements. Take $l^{100}$ such pairs per adjustable index, producing $-D d_j$.

Write $B_0$ for the total constant of this list in the parenthesis of (6). It is nonnegative and independent of the $d_j$. Each slot uses $O_b(L)$ digits before padding, and there are at most a fixed polynomial in $l$ of them, so $B_0=o(L^2)$. In particular $B_0+h+2\le L^2$ eventually.

Add the following slots, whose role is to control earlier steps where the complementary expressions need not be exact. For each threshold $b^v J_1$, $0\le v\le G$, use Section 4 with a common exponent $\ell'=3G+10$ and the corresponding least multiplier $a_v$. Insert $1000bDG$ copies of $a_v(b^{\ell'}-1)$. Let $B_1$ be the sum of their baselines $D\ell'$ counted with multiplicity. Thus $B_1=O_b(G^3)$. Take
$$
 C_0=B_0+B_1+1+h .
$$
Give every slot $2E$ digit places, including the first, and concatenate starting with the 1 in the units place. All products fit separately through $j=b^E$, since each unpadded slot uses $O_b(G)$ digits. The length is $O_b(EG^2)\le L^{46}$ eventually. Also $C_0\le L^{16}$. We have $W\equiv1\bmod b$.

For $j<J_1$ the extra slots have exactly their baseline so (10) holds. At every $j\le b^E$ they contribute at least their baseline. Since $s(jW-1)\ge s(jW)-1$, this proves (7). For $J_1\le j\le b^G$ with $j\equiv1\bmod b$, one of the threshold intervals covers $j$ and
$$
 h_{I-j}\le L^2-1000bDG . \tag{11}
$$
In this whole range $|h_{I-j}|=O_b(G^3)$ directly from the slot lengths and (5). Also $\nu_b((I-j)Z)=\nu_b(j)\le G$, since $v$ is divisible by $b^g$ and $Z$ is a unit modulo $b$.

Finally $W\bmod D$ is independent of every adjustable term, by evaluating the digit sums at $j=1$. Formula (2) implies that when $h$ runs through $0,\ldots,D-1$, $d$ runs through every class modulo $D$, since $s(W^K)\equiv W^K\bmod D$. Choose $h$ for the desired residue.

## 6. Passing a smaller carry from the right

By Section 3, the initial upper bound at $j=b^G$ is $b^{o(G)}$. Up to $j=J_1$, a positive run decreases by at least one per $b$ consecutive inputs. Indeed up to a provisional ceiling $b^{G/2}$ the gain per step is at most $DG+L^2$, and one step in $b$ has the additional loss (11). The bound on initial states and the gain on an incomplete group justify the provisional ceiling. There are enough steps to bring even the initial run below $H$ or to end it. Fresh runs from below have peak at most $H+O_b(G)$. On the negative side the signed gain is $Dr-O_b(G^3+\log T)$ or larger, and the depth on a fresh crossing is $O_b(G^3)$. Consequently at $j=J_1-1$,
$$
 -O_b(G^3)\le y\le 2H .
$$

On $J_0\le j<J_1$ the only large contribution in (10) is $A g_*(j)$. It is nonnegative, is at most $O_b(l^4)$ per step and has total $B+\eta M+O_b(lS)$ by (9) and the choice of $A$. During these $S$ steps the height has a polynomial bound in $T$, even using the crude $O_b(T)$ step bound from (3). Thus $s(y)=O_b(l)$ on the nonnegative side. The sum of the $h_i$ on **any** $b$ consecutive inputs in this interval is positive, since $A\gg_b l^2$ by (9) and every such group has a cost $g_*(j)\ge D$. So any uninterrupted positive portion can lose only $O_b(l)$ from its beginning. If a negative input occurs, its depth is $O_b(G^3+l)$ and its next output is $Dr+o(r)$. It cannot become negative again in this interval. We therefore have, at the next input $j=N+M$,
$$
 y=B+\eta M+O_b(lS+T)=B+\eta M+o(M). \tag{12}
$$
The possible single update from a negative input is included in the $O_b(T)$ term. Polynomial bounds here and below are smaller than $P$.

From now on put $j=N+u$, where $u$ decreases from $M$ towards 1, and $w=y-B$. While the adjustable terms are zero and $|w|<B$, (10) gives, with $z=-1-w$ on the negative side,
$$
 \begin{array}{ll}
 w'=F(w)+1+h-s(u-1),&w\ge0,\\
 z'=F(z)-30D-h-s(M-u),&w<0 .
 \end{array} \tag{13}
$$
In the second line $z'=-1-w'$ and we used $s(u-1)+s(M-u)=D\log_b M$.

Here is the choice of $\eta$. Take a fixed $a_0\ge2$ so large that $Da_0-1-h$ exceeds the increasing-clock constant at stride one in [AnyStride](../comparison/AnyStride.md) for all choices of $h$. Set $\eta=b^{-a_0}/2$. At (12) we have $0<w<R=M b^{-a_0}$. Until the first switch the complement $R-1-w$ follows
$$
 x'=F(x)+Da_0-1-h-s(M-u).
$$
The increasing clock starts at zero. The cited lemma keeps $x$ nonnegative and forces it to reach $R$ by clock $2R$, hence forces a switch. At a switch in (13) the new magnitude is $O_b(l)$. The negative run bound of [ExplicitCeilings](ExplicitCeilings.md) and the reverse bound of AnyStride at fixed coefficient $1+h$ keep the subsequent magnitudes $O_b(l)$. This proves the provisional condition $|w|<B$ up to the first adjustable input. It also shows why the translation in (12) needs only a fixed relative precision.

## 7. Final compression and choice of the remaining digits

Let $u_0$ be the largest integer at most $2l^3$ not divisible by $b$. At that input, $w=O_b(l)$, and the translated update in (13) without adjustment would leave $w'=O_b(l)$. Put
$$
 a_1=\lceil\log_b l\rceil,\qquad B_2=b^{12a_1}.
$$
Use $d_{N+u_0}=\lceil B_2/D\rceil$. The resulting coordinate $z=y-B-B_2$ is $O_b(l)$. For the following steps set $d_{N+u}=-4a_1$ when $b\nmid u$ and zero otherwise, reserving a short end interval specified below. For $|z|<B_2$ we have
$$
 \begin{aligned}
 z'&=F(z)+2+h-s(u-1)+D d_{N+u} &&(z\ge0),\\
 z'&=z+1+12Da_1-s(-1-z)+h-s(u-1)+D d_{N+u} &&(z<0).
 \end{aligned}
$$

To check contraction put $A_1=Da_1$. Within a provisional interval $|z|\le C_b l$ with a sufficiently large fixed constant, the state digit costs are at most $A_1+O_b(1)$ and $s(u-1)\le3A_1+O_b(1)$. For all large $l$, a negative input gains at least $3A_1$ and at most $13A_1$. A nonnegative input loses at most $8A_1$ and, when $b\nmid u$, gains at most $-2.5A_1$. When $b\mid u$ it gains at most $1.5A_1$. Two consecutive nonnegative inputs therefore decrease the state by at least $A_1$. In a positive portion only one unpaired step can raise the peak above the starting value, by at most $1.5A_1$. This proves the provisional bound by first crossing. A switch occurs within $O_b(l)$ steps, and thereafter $|z|\le 20A_1$.

Choose $u_1$ as the least integer at least $(1+\log(2+l))^2$ which is not divisible by $b$. Start at $u_1$ with the **whole** interval
$$
 B+B_2+[-20A_1,20A_1]
$$
of possible $y$. Its image before the common translation has width at most $40A_1+O_b(\log(2+a_1))$. Indeed on the lower side $s(y)=1+12A_1-s(-1-z)$ and on the upper side $s(y)=2+s(z)$, so both image intervals fit between $B+B_2-20A_1-O_b(\log(2+a_1))$ and $B+B_2+20A_1+O_b(\log(2+a_1))$. For the remaining $u_1$ steps use only $0\le d_{N+u}\le l^{100}$. All values stay in $(0,P)$ because $u_1(O_b(l)+D l^{100})=o(B)$.

The carry folds of [ChosenDrift, Sections 1, 3 and 4](ChosenDrift.md) now apply with a decreasing index. At $u_1$ we have a free translation with spacing $D$ and length $l^{100}+1$. It prepares the next input. At each group start, if the step on that input has no free translation, group it with the next input. Otherwise use one input. In the former case the first step has a fixed addition and the second has a free translation, since multiples of $b$ are isolated. Thus each group is prepared by the preceding free translation. To recall the bounds:

* For diameter $V$ above a fixed threshold choose a carry of order $\lfloor V/(2D)\rfloor$ near the middle. Placing the smallest input in a prescribed class modulo $b^R$ with $R=\lfloor V/(2D)\rfloor+2$ gives width $V/2+O_b(\log(2+V))$. For the two-input case the two placements in Section 3 of ChosenDrift can keep the intermediate set in one $b^{R+5}$-block, giving the same bound after the additional step.
* The sufficient translation length $4b^{R+5}$ is $O_b(l^{21})$ at the first fold for large $l$ and remains within $l^{100}$. Each large width falls by a factor at most $3/4$. From bounded width, use bounded placements for $\alpha$ more steps and then the pair placements of Section 4 of ChosenDrift. These identify each remaining distinct pair whose initial difference was divisible by $m$, since their difference is now divisible by $D$. There are only boundedly many such placements, with bounded moduli, as the number of distinct points decreases.

The groups take $O_b(1+\log(2+a_1))$ steps, which fit with room to spare. Any unused additions can be set to zero. This uses only the indicated progression of translations at each free index. Formula (10) ensures their independence in the entire final interval even though the multiplier was chosen once. All conclusions about the previous inputs held for every such choice, and the interval at $u_1$ was independent of them.

At time $n_*=I-N$, after $u=1$, the remaining points coincide exactly by residue of the $y$ at $u_1$ modulo $m$. At a common clock the origin $iPZ$ is the same for every path. The shifted residue doubles under each actual step, and $2$ is invertible modulo $m$. This proves (1), including its converse. $\square$

## 8. What the construction gives at a fixed external drift

Take any fixed nonnegative integer $e$. For each $1\le a<b^t$, use $\ell=\lceil ad/D\rceil$ and $Y=U b^\ell$ with $U$ a repunit of length $d-e$. The **same** $d,n_*$ work for every such $a$. For $1\le u\le X/2$ and $0\le v\le X/2$ we obtain
$$
 T_e^{n_*-a}(Y-u)=T_e^{n_*}(Y+v)
 \quad\Longleftrightarrow\quad d-u\equiv 2^a(d+v)\pmod m .
$$
Indeed the first step from below has offset $d+D\ell-1-u-s(u-1)$ at $Y$, within $X$ of $(a+1)d$ for large $T$. Use (1) with clocks $a+1$ and zero. The orbit portions within the prefix have length at most $J$ and start at offsets $O(Jb^t)$, so they stay below $b^\ell$ by a first-crossing bound (already $J^3<b^\ell$ suffices). This strengthens the adjacent-interval application in [PrescribedLag](PrescribedLag.md). The two intervals are placed by the construction and a pair of unspecified earlier orbits need not enter them.

There is also a restriction on the sets $A_J$ in [CommonTransversals](CommonTransversals.md). To avoid a conflict of notation call its large power $P_0=b^h$ and its output index $J'$. For all sufficiently large $h$, at most one element per residue modulo $m$ of $A_{J'}$ lies in
$$
 [0,b^{h-2-14\lceil h^\beta\rceil}].
$$
In fact take the lower end $J$ of its input interval $I$ and prescribe $d\equiv J'+1\bmod D$. The drift window here fits inside $I$, since $b^{-L}$ is smaller than any fixed negative power of $h$. The new height bound is below $X$, and $n_*$ is far below the disjointness horizon of that note. Thus (1) at clock zero proves the restriction. The same argument forbids a match between **any** two distinct elements in the windows of (1) for that $d$ with the indicated time correction. This does not control arbitrary gaps in the transversal.

The [finite checks](verify_single_drift.py) compare the digit formulas with direct signed steps, including composite bases, and test the threshold construction and increasing clocks on small integers. Slot multiplicities in these tests are illustrative. The unbounded assertions above use the estimates, not extrapolation from the examples.
