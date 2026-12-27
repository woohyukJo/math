# Arbitrary columns on prescribed prefix weights

Fix a sufficiently large base $b$, drift $e\ge0$ and label $\mathcal R$ as in [JointTargets](JointTargets.md). Write $s=s_b$, $D=b-1$, and $m$ for its odd part. Let $c$ be any invariant on this label, so $c(T_e(x))=c(x)$. Write $\mathcal C$ for its range. This is a finite set by [PeriodBound](PeriodBound.md) or the result on the zero label.

Take any finite list of nonnegative prefixes $u_1,\ldots,u_t$ with **pairwise different digit sums**. Choose $a\bmod D$ with $u_i+a+e\bmod m\in\mathcal R$ for each $i$. For example, arbitrarily many distinct sums in one residue class modulo $D$ are allowed. Let $L$ be a fixed positive integer.

**Theorem.** There are arbitrarily large integers $k$ and intervals $I_k\subset[0,b^k)$ of length bounded independently of $k$ with this property. Prescribe for each $i$ any function $\gamma_i:\mathcal R\to\mathcal C$. At some $x\equiv a\bmod D$ with $[x,x+L)\subset I_k$, simultaneously
$$
               c(u_i b^k+x+v)=\gamma_i(u_i+a+v+e\bmod m)
                           \qquad (0\le v<L) .                       \tag{1}
$$
Use only entries of the stated label. In particular for $L=1$, the vectors of the $t$ rows on this set of columns contain all of $\mathcal C^t$. If $c$ is field-valued and nonconstant on the label, the $t$ selected rows have rank $t$ there, in every characteristic.

### Proof

Choose an actual start for each value of $c$. Use the construction in JointTargets at the distinct local drifts $e_i=e+s(u_i)$, ignoring any mask positions outside the chosen label. Take $k=2\Lambda$ in its notation. We do not shift the prefixes to make their weights coincide. At the boundary $u_i b^k$, a positive prefix gives each chosen start an offset below $e+D(k+O(1))$ by the digit length bound, and with the correct shifted label at $e_i$. For prefix zero just take the chosen start itself. All these offsets are below the common $X$ of JointTargets since $s_0=o(\Lambda)$ and $X\ge b^\Lambda$.

The construction permits targets depending on $k$ at this point. All its candidate origins have been prepared before selecting the targets below $X$. Take the actual offset corresponding to the required color at each drift and phase. The positions used to achieve (1) in local coordinates are below $X+b^\Lambda<b^k$. Therefore the meetings really occur inside the respective physical blocks. They give (1) by invariance, with every candidate interval contained in a single $I_k$ of bounded length by the fixed differences of the $R$ values in JointTargets. In the field case subtract the constant column of one value from the columns in which just one coordinate has been changed to a second value. The resulting vectors are nonzero multiples of the coordinate vectors. $\square$

## An independence test in a square digit matrix

One can also use the $k$-digit prefixes $b^{k-1}+u_i$ for fixed $u_i<b^{k-1}$, replacing $e_i$ by $e+1+s(u_i)$ and adjusting the required residue $a$. The entry bound becomes $e+2Dk$, still below $X$. The same proof gives every pattern on these rows of the square digit matrix from [InvariantMatrix](InvariantMatrix.md) at arbitrarily large $k$. In particular, if there were a fixed number of rows and fixed distinct compatible weights on which some binary pattern was always missing for all sufficiently large $k$, the invariant could not separate two classes on the label. The assertion is about the full set of columns. The earlier rank estimates have a different advantage: they concern every sufficiently large digit length and a short initial interval of columns.

There is also a restriction in the opposite direction in the rectangles of [CommonRectangle](CommonRectangle.md). At the drifts and block sizes in part 3 of that theorem, two equal prefix sums give exactly the same local partition up to renaming its parts. No such restriction on distinct sums is needed in (1). The present result quantifies first over a fixed finite set of prefixes and then over $k$. It gives no complete array at a prescribed height.
