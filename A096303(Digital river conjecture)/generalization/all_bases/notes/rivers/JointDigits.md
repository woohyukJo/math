# Low digits after observing several trajectories

Fix $b\ge2$, $D=b-1$, $s=s_b$, a modulus $B=b^l$ with $l\ge1$, and positive integers $m,n$. Let $T_d(x)=x+s(x)+d$. Choose $d=d_0+DU$ with $U$ uniform on $0,\ldots,L-1$. The nonnegative starts $x_1,\ldots,x_m$ and $d_0\ge0$ are arbitrary and may depend on $L$.

**Theorem.** Fix $0\le h<n$. Observe
$$
 V=\big(T_d^i(x_a)\bmod B:1\le a\le m,\ 1\le i\le h\big).
$$
For any specified $a_*$ put
$$
 W=\big(T_d^i(x_{a_*})\bmod B:h<i\le n\big).
$$
The joint law of $(V,W)$ is within $o(1)$ in total variation of the product of the law of $V$ and the uniform law on $(\mathbb Z/B\mathbb Z)^{n-h}$. The error is uniform in the starts and the intercept of the drift progression.

The rows at the same time can agree identically. No independence between those rows is asserted. In particular, if $E$ is a condition on the observed prefixes and $w$ is a specified future word, then
$$
 \Pr(E,\ W=w)=B^{-(n-h)}\Pr(E)+o(1). \tag{1}
$$
This is an absolute error. Division by an arbitrarily small probability of $E$ is not justified.

## 1. The general induction

Consider a finite array
$$
 Y_{a,i}=C_{a,i}+c_{a,i}U+\sum_{j<i}s(Y_{a,j}),
 \qquad 1\le a\le m,\quad 1\le i\le n ,
$$
where $C_{a,i}\ge0$ are arbitrary, the coefficients $c_{a,i}$ are fixed positive integers, and $c_{a_*,1}$ is prime to $b$. We prove by induction on $n$ that $Y_{a_*,n}\bmod B$ is asymptotically uniform and independent of **all** residues in columns before $n$, in the total variation sense above. The case $n=1$ follows by reduction of $U$ modulo $B$. Successive applications at columns $n,n-1,\ldots,h+1$, projecting away the unused entries, prove the theorem by the triangle inequality. For the river the intercepts are $x_a+s(x_a)+i d_0$ and the slopes $iD$.

We may take $L=b^k$. The general case follows by partitioning $[0,L)$ into full intervals of length $b^{\lfloor(\log_b L)/2\rfloor}$ and a negligible remainder, absorbing the left endpoints into the intercepts. When taking mixtures the target last coordinate always has the same uniform law.

We recall the two digit cuts of [DigitSteering, Section 2](DigitSteering.md), here only for shift zero. Put $P=b^k$ and $E_0=nDk$. Apart from $O(1+k)$ discarded $U$ we can partition into a bounded number of intervals on which every high quotient $Q_{a,i}=\lfloor Y_{a,i}/P\rfloor$ is constant. Indeed in order of increasing $i$ cut
$$
 C_{a,i}+c_{a,i}U+\sum_{j<i}s(Q_{a,j})
$$
at multiples of $P$, discarding the last $E_0$ residues on each piece. The omitted sum of lower digit costs lies between zero and $E_0$. All slopes are nonzero and fixed, so successive subdivisions and exclusions have the asserted bounds.

Set $k_1=\lfloor k/3\rfloor$, $k_2=\lfloor2k/3\rfloor$, $P_1=b^{k_1}$. Within each piece keep whole intervals of length $b^{k_2}$, losing $o(1)$ probability. On one such interval write $U=U_*+u+P_1 v$, with $0\le u<P_1$ and $0\le v<b^{k_2-k_1}$ independent uniforms. Expose $u$. Cut the preceding expressions at $P_1$ after removing $Q_{a,i}P$ and setting $v=0$. Discard the final $E_0$ residues for each cut at cost $O((1+k)/P_1)$. Thus, with $v$ still uniform, the low parts satisfy
$$
 X_{a,i}=Y_{a,i}\bmod P_1
   =d_{a,i}+\sum_{j<i}\big(s(p_{a,j}+c_{a,j}v)+s(X_{a,j})\big), \tag{2}
$$
where $d_{a,i},p_{a,i}$ are fixed nonnegative integers. All first-column low parts are fixed. Also $B\mid P_1$ for large $k$.

## 2. One switch with positive partial sums in every row

We need two equally long strings of digits of $v$, chosen after fixing the lower digits, with the same outgoing carry for every $p_{a,i}+c_{a,i}v$. Write $\delta_{a,i}$ for the change of digit sum when using the second string. We require
$$
 A_{a,i}:=\sum_{j\le i}\delta_{a,j}>0\quad(1\le i<n),
 \qquad \gcd(A_{a_*,1},b)=1. \tag{3}
$$
The length will depend only on the fixed array of slopes, $b,m,n$.

First take a single slot of $f$ digits, writing $p$ for the incoming quotient in a selected first-column entry of slope $c$. Compare the slot $w+1$ with the slot $w$, in that order. Choose $R$ large with $b^R>\max c_{a,i}$ and
$$
 p+cw\equiv b^R-z\pmod{b^{R+1}},\qquad
 1\le z\le \gcd(c,b^{R+1}).
$$
Such a $z$ and congruence class of $w$ exist by linear congruence. Since $z\le c$, the change on the selected entry is
$$
 DR-s(z-1)-1-s(c-z). \tag{4}
$$
The order-$R$ digit changes from one to zero and the digits below it are complemented on the $w$ side. For the reference entry $z=1$, and we choose $R$ so that $DR-1-s(c_{a_*,1}-1)\equiv1\bmod b$. Increasing $R$ in this class makes (4) arbitrarily large for **every** possible target and incoming quotient.

Choose $f$ sufficiently large to avoid an outgoing carry difference in any entry. Indeed the congruence class supplies at least $b^{f-R-1}$ choices in $[0,b^f)$, whereas each slope $c_{a,i}$ excludes at most $c_{a,i}$ choices by crossing a multiple of $b^f$. Also exclude $b^f-1$. Every other entry loses at most $s(c_{a,i})$ by subadditivity in the change from $w+1$ to $w$.

Use a bundle of $1+(m-1)b^2$ successive slots. Target the reference entry once and the first entry of each other row $b^2$ times. In each slot determine the pair as above by a fixed rule. The incoming quotients for later slots are independent of the orientations chosen earlier. In each group of $b^2$ select $b$ slots with identical change **modulo $b$** in the reference entry. Switch those and the reference slot, leaving all others unchanged. This defines a single pair of bundle strings, with reference change congruent to one modulo $b$. In each row at least one first-column change is as large as (4). All losses in the entire bundle are bounded by the number of slots times $\sum_{a,i}s(c_{a,i})$. Choosing $R$ above this fixed requirement proves (3).

## 3. Eliminating the first column

Expose successive bundles from low to high. For each determine whether it is one of its two selected strings. On failure expose it fully, and on success leave the orientation hidden. No future choice uses such an orientation, by the common carry property. The trials have constant success probability $2/b^{f(1+(m-1)b^2)}$ and are independent, by conditioning successively. Conditional on the exposed data, the hidden orientations are independent fair bits.

Except for probability $o(1)$ there are at least a fixed positive multiple of $k$ successes. There are only finitely many possible change arrays $\delta$. Retain a most frequent one and reveal the remaining orientations and leftover digits. For $J\gg k$ retained bundles the digit sums in (2) are
$$
 s(p_{a,i}+c_{a,i}v)=h_{a,i}+\delta_{a,i} Z,\qquad
 Z\sim{\rm Bin}(J,1/2)
$$
with $h_{a,i}$ the sums at zero switches. Substituting in (2), columns $2,\ldots,n$ have the same triangular form with slopes $A_{a,i-1}$, fixed nonnegative intercepts (including the first-column low digit cost), and $Z$ in place of $U$. By (3) all the required slope hypotheses still hold. The set of possible slope arrays is finite.

Average the binomial probabilities on intervals of length $\lfloor J^{1/4}\rfloor$, discarding a possible last short interval. The total error is $O(J^{-1/4})$, since the maximum mass is $O(J^{-1/2})$ and the total variation of successive masses is at most twice this maximum. On each full interval absorb its left endpoint in the intercepts and apply the induction hypothesis. The original first-column residues were fixed in this conditioning, so they can be included in the observed vector. Averaging the uniform errors and restoring the discarded events proves the assertion. $\square$

The application to several possible starting edges appears in [EdgeChoices](EdgeChoices.md).

The [switch checks](verify_edge_choices.py) compare the two whole bundle products for several arrays including slopes not coprime to the base.
