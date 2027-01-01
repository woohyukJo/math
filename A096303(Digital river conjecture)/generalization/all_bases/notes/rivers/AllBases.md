# The meeting criterion for digital rivers in every integer base

**Status.** Proof candidate. The [English article](../../papers/MeetingInEveryBase/MeetingInEveryBase.pdf) and [its source](../../papers/MeetingInEveryBase/MeetingInEveryBase.tex) give a unified exposition with a versioned mathematical supplement. This shorter note traces the argument through the working files. Lean verifies the [classification through base 256](LeanThrough256.md) with native arithmetic above base ten, the zero cycle in every base, and several general ingredients. The [current handoff](../../lean/handoff/README.md) records the remaining formal obligations. The full argument depends on finite computations and has not been independently refereed.

## 1. Statement

Let $b\ge2$ be an integer and $s_b$ the sum of the base-$b$ digits. Fix an integer $e\ge0$. The river from $x$ is the forward orbit of
$$
                       T_e(x)=x+s_b(x)+e
$$
on the nonnegative integers with $x+e>0$. Write $D=b-1=2^\alpha m$ with $m$ odd.

**Theorem.** The following three statements are equivalent for any two permitted starts $x,y$.

1. Their rivers have a common value.
2. $x+e$ and $y+e$ lie on the same cycle of multiplication by two modulo $m$.
3. There exist $u,v\ge0$ with $2^u(x+e)\equiv2^v(y+e)\pmod D$.

In particular
$$
   \boxed{\quad
   (\exists i,j\ge0)\ T_e^i(x)=T_e^j(y)
   \quad\Longleftrightarrow\quad
   (\exists k\ge0)\ x+e\equiv 2^k(y+e)\pmod m .
   \quad}
$$
The counts $i,j$ need not agree. There is no restriction on the size of the starts or on the common drift.

The zero-drift version of statement 3 was proposed by butter-imbiber in two comments on 7 March 2021 in [Convergence of rivers of numbers](https://mathoverflow.net/questions/385747/convergence-of-rivers-of-numbers). Examples include the binary problem [OEIS A096303](https://oeis.org/A096303) and the decimal questions [A230107](https://oeis.org/A230107) and [A230299](https://oeis.org/A230299). If the extra start $x=e=0$ is admitted, it is a fixed point and forms a separate class.

## 2. Proof

Since $b\equiv1\bmod D$,
$$
                       T_e(x)+e\equiv2(x+e)\pmod D.
$$
A common value proves statement 3. Reduction modulo $m$ and invertibility of two give statement 2. Conversely an equality modulo $m$ lifts to the congruence in statement 3 after multiplying both sides by $2^\alpha$.

It remains to prove sufficiency of a common cycle. The [combined Lean theorem](../../lean/Classification/Native/Through256.lean) gives it through base 256. At every higher base the cycle of zero is covered by [AlignedZero](../../../zero_cycle/notes/AlignedZero.md). For a nonzero cycle lift each of its residues modulo $m$ to the unique multiple of $2^\alpha$ modulo $D$ and negate it. This is again a doubling cycle, of the same length. These are the phases used to index the auxiliary comparisons.

Use the [entrance theorem](EntranceChain.md) on this cycle. At a suitable boundary all members of a finite list have a common continuation. A path missing that list would have to repeat a clock in each of a succession of blocks. Read the blocks backwards. In each block except the first in physical time, an upper bound on early progress forces the repetition to be unique. As a result, the groups of phases immediately before the repetitions must be consecutive in doubling order. The estimates exclude precisely that string.

There are two sources for the exclusion. A known exit on the group **after** a repetition can force the path back into an accepted interval. The fast comparison on the group **before** it can do the same at a common choice of height. Sections 4 and 5 of the entrance theorem give the two implications. The supporting estimates are as follows.

* [FiniteEntrance](FiniteEntrance.md) supplies one test on all 1,142 nonzero cycles from 11 through 256. Its input estimates use [GeneratedCycles](GeneratedCycles.md) through base 127 and [SuffixEntrance](SuffixEntrance.md) from 128 through 256. The same recursion on admissible coefficients excludes every string by the tenth block.
* [From128](From128.md) gives the remaining speed and time estimates. [MovingRows](MovingRows.md) covers every period in 257 through 262,143 with generated parameters. [BandEntrance](BandEntrance.md) supplies the remaining cases below $2^{22}$, with [a uniform bound](MiddleDepth.md) when $b\ge2^{21}$ and $\ell\le b/48$. From $2^{22}$ the [same depth rule](MiddleDepth.md) applies to all periods using [LongPeriods](../comparison/LongPeriods.md) and [CommonDepth](CommonDepth.md). No ordered phase list is generated there. Only $b<2^{23}$ with reduced denominator $b-1$ and period greater than $b/40$ still calls for a comparison on a particular radix, as detailed in [BandScan](../comparison/BandScan.md).

These bounds cover all bases, and the same construction applies to both prescribed starts at their fixed drift. This proves the theorem. $\square$

## 3. The mechanism behind sufficiency

The following describes the role of the estimates in the nonzero-cycle argument. It is useful to distinguish three kinds of integers that occur in the proof. The drift $e$ of the original problem is fixed. Removing a high prefix $z$ on a block of width $b^n$ gives an effective drift $e+s_b(z)$. The coefficient of the comparison below depends on that effective drift and on the scale.

Write $P=b^h$ and $H=Dh$. In a block of width $P^2$ with effective drift $P-H-a$, write the position in local coordinates as $(t+1)P-1-w$. If $0\le w<P$, then
$$
 s_b((t+1)P-1-w)=s_b(t)+H-s_b(w),\qquad
              w'=w+s_b(w)+a-s_b(t).
$$
Normally the clock advances from $t$ to $t+1$. If the tentative depth reaches $P$, subtract $P$ and use clock $t$ again. On a negative input the adjacent row gives the corresponding signed formula. On each uninterrupted portion the normalized phase satisfies $w-t+a-1\equiv2^t p\bmod D$ on the stable lift. Repeating a clock doubles $p$. Since only finitely many initial steps are needed to reach the stable subgroup, the physical placement can be taken far beyond both starts.

The proof uses three facts in sequence.

1. **Timing.** The clock sum $s_b(t)$ and the position sum $s_b(w)$ can both be split at the same power. On a nonnegative excess the changed coefficient is the old coefficient plus the spatial prefix sum minus the clock prefix sum. Upper bounds on excursions and lower bounds on passage times then apply again at smaller scales. A jump that crosses a higher carry must be accounted for. [RowBarriers](RowBarriers.md) and [CenteredCells](CenteredCells.md) give two ways to do so.
2. **Entry.** Place successive blocks with effective drifts differing by one. A late repetition leaves only a small depth, and a sufficiently early repetition allows a new launch. A path avoiding both possibilities must repeat in consecutive prescribed time intervals. The repetition rule orders the possible failures around the doubling cycle. At small bases one can rule out the required string by certifying a group in every short interval. At larger bases the coefficients at which speed $b$ first becomes possible impose additional restrictions on the preceding phases. See [EntranceChain](EntranceChain.md), [VariableHeights](VariableHeights.md) and [CircularReturns](CircularReturns.md).
3. **Meeting.** At the final block a first hit at output clock $P-\tau$ with output $P+w_*$ gives the physical position $Y-\tau P-1-w_*$, where $Y$ is the right endpoint. The relevant pairs $(\tau,w_*)$ range over a fixed finite set with $\tau>0$. [FiniteBridge](FiniteBridge.md) gives each member a row determined by its phase. At a common later row the offsets agree modulo $b-1$. A carry then joins any two of them exactly, and this can be repeated without losing earlier equalities. This is where different iteration counts are essential.

The finite computations in the proof certify the hypotheses of these arguments. The arbitrarily large physical placements and the induction over digit lengths are mathematical steps.

## 4. Consequences

Meeting is an equivalence relation since two orbits that intersect share the entire tail after the intersection. Every doubling cycle occurs, since the permitted values of $x+e$ contain a full set of residues modulo $m$. Consequently the exact number of meeting classes is independent of $e$ and equals
$$
                  \sum_{q\mid m}\frac{\varphi(q)}{\operatorname{ord}_q(2)},
                    \qquad \operatorname{ord}_1(2)=1 .
$$
Indeed a residue of additive order $q$ has period $\operatorname{ord}_q(2)$ under doubling. There are $\varphi(q)$ such residues. In particular there is a single meeting class precisely when $m=1$, equivalently $b=2^\alpha+1$.

A cycle of length $\ell$ gives a class of natural density $\ell/m$. Two independent uniform starts in an expanding initial interval therefore have limiting meeting probability
$$
                \frac{1}{m^2}\sum_{q\mid m}\varphi(q)\operatorname{ord}_q(2).
$$
In base ten the cycle lengths modulo nine are $1,2,6$, giving three classes with densities $1/9,2/9,6/9$ and probability $41/81$.

Every finite collection in one class has a common visited value. This follows by adjoining one path at a time and using the common tail. A function on permitted starts, with values in any set, is invariant under $T_e$ precisely when it factors through the doubling cycle of $x+e$ modulo $m$.

For a pair that meets, the lag $j-i$ is unique since the paths are strictly increasing. If $\ell$ is their period, this lag is determined modulo $\ell$ by $x+e\equiv2^{j-i}(y+e)\pmod m$. The congruence need not determine the lag as an integer.
