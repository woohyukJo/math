# Uniform low digits in a triangular system

This is a digit lemma for the varying-drift experiment of [RandomDrift](RandomDrift.md). Write $b\ge2$, $D=b-1$ and $s=s_b$. Let $U,V$ be independent uniform integers in $[0,b^w)$. Let $n=\lfloor w^{1/7}\rfloor$, $B=b^{\lceil2\log_b n\rceil}$. For fixed nonnegative integers $C_i$, consider
$$
 A_i=C_i+iU+(i-1)DV,\qquad
 Y_i=A_i+\sum_{j=1}^{i-1}s(Y_j),\qquad 1\le i\le n . \tag{1}
$$
Assume $Y_i<b^{Cw}$ for all inputs and some fixed $C$. Then for every fixed $A>0$ the total variation distance from $(Y_i\bmod B)_{i=1}^n$ to independent uniform residues is $o(w^{-A})$, uniformly in the constants $C_i$. The constants in the error can depend on $b,C,A$.

The challenge here is the arbitrary list $C_i$. We will use four choices of one digit block to isolate one coordinate in an alternating sum.

## 1. Separating the feedback

Put $r_0=\lfloor w/2\rfloor$, $P=b^{r_0}$. Each $A_i\bmod P$ is uniform since $\gcd(i,(i-1)D,b)=1$. With probability $1-O_{b,C}(n^2w/P)$ the residues $A_i\bmod P$ all lie below $P-nD\lceil Cw\rceil$. This event is determined by the low $r_0$ digits of $U,V$. Condition on good values of those digits. There is no carry across position $r_0$ from the sum in (1).

Write $H_i=s(\lfloor A_i/P\rfloor)$. The exposed digits together with $H_1,\ldots,H_{k-1}$ determine $Y_1,\ldots,Y_k$ modulo $P$, by recursion in (1). Moreover $Y_{k+1}\bmod B$ is $H_k$ plus a function of that same data, modulo $B$. We used $B\mid P$ for large $w$. Thus it suffices to show that the joint law of
$$
 (H_1,\ldots,H_{k-1},H_k\bmod B)
$$
is close to its marginal on the first $k-1$ coordinates times uniform on the last one, for each $1\le k<n$. The *unconditional* residue of $Y_1=C_1+U$ is already uniform.

## 2. Four choices in one block

Let
$$
 h_0=4bn,\quad L=Dh_0,\quad R=2bn.
$$
Choose $M$ the least power of $b$ at least $100 b^3 n^2$, and $Q$ the least power of $b$ at least $100 b^4 n^2 M^2$. A block has length $\log_b Q=O_b(\log(2n))$ and starts at some position $r\ge r_0$ with $b^r Q\le b^w$. Let $u,v$ denote the two block values, and let $c_i$ be the block value of $C_i$. At site $i$ in (1) write
$$
 a_i=c_i+i u+(i-1)D v .
$$
The digit block of $A_i$ is $(a_i+z_i)\bmod Q$ where the incoming carry $z_i$ is in $[0,R]$, since $i+(i-1)D+1\le R$.

We seek four pairs of block values of the form
$$
 (u+D t,v-t),\qquad t\in\{0,h_0,M,h_0+M\}. \tag{2}
$$
Under these changes every $a_i$ increases by $Dt$. We require these properties of the initial pair:
* All four pairs lie in the block square $[0,Q)^2$.
* For $1\le i\le k$, $a_i\bmod Q<Q-R-D(M+h_0)$. Thus no change of the outgoing carry is possible for a fixed incoming carry.
* The residue of $a_k$ modulo $b^2M$ belongs to $[M-L,M-R)$.
* For every $i<k$, $a_i\bmod M<M-L-R$.

**Availability.** A uniform initial pair has the third property with probability $(L-R)/(b^2 M)\gg_b1/n$. Indeed $a_k$ is uniform modulo $b^2M$. Conditional on any specified value there, $a_i\bmod M$ for $i<k$ is invariant under a subgroup of index at most $n$. To see this, translation by $((k-1)D,-k)$ in the block square modulo $Q$ preserves $a_k\bmod b^2M$ and adds $(k-i)D$ to $a_i$ modulo $M$. The generated subgroup has index $\gcd(k-i,M)\le n$. Thus the conditional distribution is a mixture of uniform measures on such cosets. An interval of length $L+R$ therefore has probability at most $(L+R+n)/M$. A union bound over $i<k$ gives conditional failure probability at most $n(L+R+n)/M<1/4$.

Unconditionally the first two properties fail with probability at most
$$
 \frac{(D+1)(M+h_0)+n(R+D(M+h_0))}{Q}=O_b(n^{-3}),
$$
using uniformity of each $a_i\bmod Q$. Hence for large $w$ at least $c_b Q^2/n$ initial pairs qualify. Each point of the block square lies in at most four candidate sets (2), so greedy disjoint selection keeps at least one sixteenth of the candidate sets. A uniform block pair therefore belongs to one of the selected sets with probability at least $c'_b/n$.

**Alternating sum.** For a fixed incoming carry let $f_i(t)$ be the digit sum of the block at site $i$ under (2). Then
$$
 f_i(0)+f_i(M+h_0)-f_i(h_0)-f_i(M)
 =\begin{cases}
 0,&i<k,\\
 -D,&i=k .
 \end{cases} \tag{3}
$$
For $i<k$ addition of $L$ never crosses a multiple of $M$. Its digit sum change is independent of the simultaneous addition of $DM$. At $k$ it crosses exactly one such multiple. Before the crossing the two digits in units of $M$ are both zero, or, after adding $DM$, represent $D$. The carry from adding $L$ changes these upper parts from 0 to 1 or from $D$ to $b$, respectively. The lower digits have the same change in both cases. This gives $(1-D)-1=-D$. The requirements above work for every possible incoming carry, so (3) holds in all the chosen sets.

## 3. Independence of the new coordinate

Use disjoint available blocks above $r_0$. The families of sets (2) in each block depend only on the constants and the block position. Expose which sets are hit, leaving the four choices uniform when a set is hit. Expose all other digits. The unexposed choices are independent. Processing from low to high positions, the incoming carries to each block are fixed: the outgoing carries from each selected block do not depend on its particular choice. Thus the vector of $H_i$ for $1\le i\le k$ is a constant vector plus a sum of independent block vectors satisfying (3).

Let $T=\lceil DCw\rceil+2$, so $0\le H_i<T$. Use the finite group
$$
 (\mathbb Z/T\mathbb Z)^{k-1}\times\mathbb Z/B\mathbb Z
$$
for the first $k-1$ full coordinates and the last residue. At a frequency nonzero on the last coordinate, say with last frequency $l\ne0\bmod B$, each selected block's four complex character values $z_0,z_1,z_2,z_3$ have absolute value one and satisfy
$$
 z_0 z_3/(z_1 z_2)=\exp(-2\pi i Dl/B)
$$
up to the sign convention for Fourier transforms. Since $\gcd(D,B)=1$, the right side has distance at least $4/B$ from 1. Thus two of the four values have distance at least $2/B$, by the triangle inequality. The identity
$$
 \left|\tfrac14\sum z_j\right|^2
 =1-\tfrac1{16}\sum_{i<j}|z_i-z_j|^2
$$
bounds the character expectation by $\exp(-c/B^2)$.

Average the product bound over the independent selections. With at least $c_b w/\log(2n)$ blocks and selection probability at least $c'_b/n$ in each, every such Fourier coefficient is bounded by
$$
 \exp\left(-\frac{c''_b w}{nB^2\log(2n)}\right).
$$
This works conditionally on the initially fixed good low digits. The coefficients with zero last frequency are unchanged when the last coordinate is replaced by an independent uniform residue. Finite Fourier inversion and summation of absolute differences give a distance at most
$$
 T^{k-1} B\exp\left(-\frac{c''_b w}{nB^2\log(2n)}\right).
$$
Its logarithm is at most $O_{b,C}(n\log w)-c'''_b w^{2/7}/\log w$ since $n\le w^{1/7}$ and $B<bn^2$. This bound beats every inverse power of $w$ after exponentiation.

By Section 1 the same error applies to replacing $Y_{k+1}\bmod B$ by a fresh uniform residue jointly with all previous low residues. Average over the initial low digits, adding the exceptional probability there. Sum these errors over $1\le k<n$, using the exact unconditional uniformity at $k=1$ for $Y_1$. This proves the lemma. $\square$
