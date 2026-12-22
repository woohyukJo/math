# Low digits along a digital river

Fix $b\ge2$ and $D=b-1$. Let $s(x)=s_b(x)$, $T_d(x)=x+s(x)+d$ and $x_i=T_d^i(x)$, with $x,d\ge0$. We prove that the low digits at a growing number of consecutive times have approximately the product distribution when the initial integer is sampled uniformly. The result is used in [LocalMeeting](LocalMeeting.md).

We measure errors by total variation distance, the supremum of the discrepancy over events. All constants below may depend on the fixed base. The argument uses disjoint blocks of digits of a start and a drift. For a fixed drift the high digits of the random start will supply the needed random drift on a shorter block.

## 1. Independent blocks in two integers

Suppose that the low $w$ digits of both $x$ and $d$ are independent uniform digits, also independent of all their higher digits. Fix $n\ge2$, $B=b^l$, $1\le l\le w/3$, and put
$$
 x_i=x+id+R_i,\qquad R_i=\sum_{j<i}s(x_j).
$$
Assume $R_i<b^{\lfloor w/2\rfloor}$ through $i=n$, uniformly over the integers in the experiment. For $w\ge C_b\log(2n)$ the joint distribution of
$$
 (x_0,\ldots,x_{n-1})\bmod B
$$
differs from $n$ independent uniform residues by at most
$$
 n B\exp\left(-\frac{c_b w}{n^2 B^2\log(2n)}\right) . \tag{1}
$$

### Changing a single digit sum

Fix $0\le k<n-1$. The aim is to randomize $x_{k+1}\bmod B$ without changing the previous residues. Let $M=b^h$ be the least power at least $8(n+1)^2$. Use disjoint blocks of $h+2$ digits in positions $\lfloor w/2\rfloor,\ldots,w-1$, identically placed in both integers. A block starting at position $r$ has digits of total place value $b^r a$ in $x$ and $b^r c$ in $d$, with $0\le a,c<b^2M$.

Call a block selected when
$$
 2n\le c<3n,\quad
 a=M(V+1)-kc+g,\qquad
 0\le g<n,\quad V\in\{b-1,b(b-1)\}. \tag{2}
$$
These are $2n^2$ distinct pairs in the allowed range. At a selected block keep $c,g$ fixed and switch between the two choices of $V$. For $i\le k$ the incoming carry from the positions below the block is
$$
 u_i=\left\lfloor\frac{(x\bmod b^r)+i(d\bmod b^r)+R_i}{b^r}\right\rfloor,
 \qquad 0\le u_i\le i+1 .
$$
For $i<k$ the block value in $x_i$ is
$$
 a+ic+u_i=MV+\big(M-(k-i)c+g+u_i\big).
$$
The parentheses lie in $[0,M)$ because $g+u_i<2n$ and $kc<M$. At $i=k$ the value is $M(V+1)+g+u_i$, with $0\le g+u_i<M$. No carry leaves the block at any of these times, for either choice. These statements include $k=0$, for which only the last formula is needed.

The two possible $V$ have the same digit sum $D$. Therefore the switch leaves $s(x_i)$ unchanged for all $i<k$, by induction since each such equality preserves the next $R_i$. At $i=k$ the upper parts are instead $b$ and $b(b-1)+1$, of digit sums 1 and $D+1$. Thus changing the first choice to the second adds **exactly $D$** to $s(x_k)$. The earlier residues, including $x_k\bmod B$, are unchanged since $r\ge l$. Modulo $B$ the only change through time $k+1$ is an increase of $D$ in $x_{k+1}$. The reasoning holds with every other block fixed in any of its allowed configurations.

### Mixing the new residue

Expose everything except the orientations of selected blocks, revealing their positions and the values $c,g$. If there are $J$ selected blocks their orientations remain independent fair bits. Conditional on the exposed data, the previous residues are fixed and the new one is a translate of $D$ times a binomial variable with parameters $J,1/2$.

Since $\gcd(D,B)=1$, the absolute values of the nonconstant Fourier coefficients of this distribution are at most $\cos(\pi/B)^J\le\exp(-cJ/B^2)$, with the zero-trial case bounded by 1. Indeed the coefficient at frequency $a$ is, up to a unit complex factor, $((1+\exp(2\pi i aD/B))/2)^J$. Fourier inversion and the triangle inequality bound the distance to uniform by $B\exp(-cJ/B^2)$.

There are at least $c_b w/\log(2n)$ available blocks. Each is selected independently with probability $2n^2/(b^2M)^2\ge c_b/n^2$. Averaging the conditional bound using the binomial formula gives
$$
 B\exp\left(-\frac{c_b w}{n^2 B^2\log(2n)}\right).
$$
This bounds the distance between the joint law through time $k+1$ and the true earlier law times one fresh uniform residue. The selected positions may depend on which $k$ is being proved. We need no simultaneous selection for different times. Since $x_0\bmod B$ is uniform, summing the bounds proves (1).

## 2. Choice of parameters

Take
$$
 n=\lfloor w^{1/7}\rfloor,\qquad B=b^{\lceil 2\log_b n\rceil}.
$$
Then $n^2\le B<bn^2$ and (1) is $o(w^{-A})$ for every fixed $A>0$. This follows since $w/(n^2B^2\log(2n))\gg_b w^{1/7}/\log w$. We use these parameters in both sampling results below.

**Two random integers.** Let $J$ tend to infinity, let $x$ be uniform on $0,\ldots,3J-1$ and let $d$ be independently uniform on $J,\ldots,2J-1$. With $w=\lfloor(\log_b J)/2\rfloor$ the error relative to independent uniform residues through time $n-1$ is still $o(w^{-A})$ for each $A>0$.

Indeed discard the incomplete end blocks of length $b^w$ in each interval, losing probability $O(J^{-1/2})$. Inside complete blocks the low digits have exactly the required product law. All states through time $n$ are at most $O_b(nJ)$, as follows by induction using $s(x)=O_b(1+\log(1+x))$. In particular $R_i=O_b(n\log J)<b^{\lfloor w/2\rfloor}$ for large $J$.

## 3. One random start and an externally fixed drift

**Theorem.** Let $e\ge0$ be fixed and $x$ uniform on $0,\ldots,X-1$. Put $M=\lfloor\log_b X\rfloor$ and take
$$
 w=\lfloor(\log_b M)/4\rfloor.
$$
Then $(T_e^i(x)\bmod B)_{0\le i<n}$ has distance $o(w^{-A})$ from the product of uniform distributions for every fixed $A>0$.

### An elementary smoothing bound

For the sum $S$ of $m$ independent uniform base-$b$ digits, its law and its translate by 1 have distance $O_b(m^{-1/2})$. To see this, expose which digits are in $\{0,1\}$ and the values of all other digits. The remaining sum is a translate of a fair binomial variable. Its distance to its shift by 1 is its maximum atom by unimodality and telescoping. For $j$ fair trials the maximum atom is $O((j+1)^{-1/2})$. For example the central probability at $2k$ is $\prod_{l=1}^k (1-1/(2l))\le(k+1)^{-1/2}$, and one more trial cannot increase the maximum. The number of fair trials has mean $2m/b$ and variance at most $2m/b$, so the probability of fewer than $m/b$ trials is $O_b(1/m)$ by the second moment bound. Averaging proves the assertion.

If an integer distribution $(p_j)$ has distance $\epsilon$ to its translate by 1, replacing its masses by their average on each consecutive aligned block of size $R$ changes it by at most $R\epsilon$. Indeed the sum of absolute deviations on a block is bounded by $R$ times the sum of adjacent absolute differences on that block. This gives a joint statement about the low digits and the high part, which is stronger than just uniformity of the residue.

### Separating the prefix

Let $l_0=\lceil3\log_b M\rceil$ and $m_0=\lfloor M/2\rfloor$. Discard an incomplete end block of length $b^{m_0+l_0}$, of relative size $O_b(M^3 b^{-M/2})$. On the remaining range write
$$
 x=H b^{l_0}+y,\qquad 0\le y<b^{l_0}.
$$
The suffix $y$ is uniform and independent of $H$. The low $m_0$ digits of $H$ are themselves uniform and independent of its higher digits.

The local drift is $d=e+s(H)=O_{b,e}(M)$. Until a carry beyond the suffix, $T_e$ acts on $y$ exactly as $T_d$. For the whole time window through $n$ the probability of any such carry is $O_{b,e}(n M/b^{l_0})$, since the total displacement before crossing is $O_{b,e}(nM)$. Thus we may use the local paths with this error.

Conditional on the higher digits of $H$, the distribution of $d$ is a translate of the sum of $m_0$ uniform digits. By the smoothing bound we may average its probabilities in aligned blocks of length $b^w$ with error $O_b(b^w M^{-1/2})=O_b(M^{-1/4})$. After averaging, the low $w$ digits of $d$ are independent uniform digits, independent of the higher part and of $y$. Nonnegativity is preserved since the blocks start at multiples of $b^w$. The new drift remains $O_{b,e}(M)$.

In this experiment the local path starts below $b^{l_0}$ and has digit sums $O_{b,e}(\log M)$ for all $n$ steps, so its accumulated digit sum is $O_{b,e}(n\log M)<b^{\lfloor w/2\rfloor}$. Section 1 now applies. The suffix separation does not change residues modulo $B$, and all the errors just incurred are $o(w^{-A})$ for every fixed $A>0$. This proves the theorem. $\square$
