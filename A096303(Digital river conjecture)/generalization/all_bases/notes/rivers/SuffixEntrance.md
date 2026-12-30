# Testing only the possible strings of last holds

**Status.** Hand proof candidate with integer and rational checks. One criterion covers all 742 nonzero cycles in bases 128 through 256. The gain comes from retaining the order of the groups and testing an upper bound on each group only where the group can occur. Each time exclusion uses a single weight. The [checker](verify_suffix_entrance.py) derives the seven additional group floors from the inequalities.

[FiniteEntrance](FiniteEntrance.md) uses these data in one test from 11 through 256. Keeping the full sets of coefficients reduces the 1,574 tests on possible strings here to 1,542 and removes the need to check a closing edge.

**Theorem.** For $128\le b\le256$, let $m$ be the odd part of $b-1$ and put $T_e(x)=x+s_b(x)+e$ with $e$ a fixed nonnegative integer. For every $x,y\ge0$ with $x+e,y+e>0$,
$$
      (\exists i,j\ge0)\ T_e^i(x)=T_e^j(y)
         \quad\Longleftrightarrow\quad
      (\exists t\ge0)\ x+e\equiv 2^t(y+e)\pmod m.
$$

Reduction modulo $m$ proves necessity. For sufficiency the zero label is covered by [AlignedZero](../../../zero_cycle/notes/AlignedZero.md). Fix a nonzero label, with period $\ell$ on its negative stable lift. Index its rotation orbits by the classes modulo $G$, the part of $\ell$ supported on primes dividing $b$.

## 1. The input bounds

Use $D=b-1$ and the coefficients of [RadixBand](RadixBand.md). The first two finite comparisons in Section 4 there give
$$
        d\le d_i\le c_i\le a_i\le a_+\le C,\qquad
           g\le g_i\le d+.60b .
$$
Here $c_i$ is the threshold for a linear peak bound, $a_i$ the first coefficient of a unit line, and $g_i$ the first coefficient with speed $b$. The initial value of $d_i$ is the common floor supplied by [DigitWitness](../comparison/DigitWitness.md). Section 3 below can increase the floor on a group, and $d=\min_i d_i$ uses the final values. We have the common early condition at $C$, and near passage on every orbit at $a_+$. As detailed below, it is the weight test that ensures the existence of $a_i$ and its stated upper bound.

Write $M_f$ for the least possible coefficient for a failed test on orbit $f+1$ in the inverse calculation of [RadixBand, Section 4](RadixBand.md), with $M_f=0$ when none survives. This index shift matters. A failure at $g_i$ requires a zero lead on the preceding phases by [BackwardPhases, Section 1](BackwardPhases.md). In particular it implies $0<M_{i-1}\le g_i$. Let $N$ be the sufficient length computed by that inverse test. A string of $N$ consecutive failures is impossible, using the closing condition if a complete circle occurs. This deduction concerns the speed coefficients and the phase tests, independently of the subsequent choice of weights.

## 2. One inequality for an entire interval of unit coefficients

Put $h=C-d$. The checked sizes are
$$
 \begin{gathered}
 C\le\lceil b/3\rceil,\quad b+d-2\ge\lceil b/2\rceil+8,\quad
               g-C\ge6,\qquad g-d>2h+4,\\
           h+N+1<.139b,\qquad 2h+N+5\le b .
 \end{gathered}
$$
Use $L_z=1+z+\cdots+z^{b-1}$. First require one weight $0<r<1$ with
$$
             L_r r^{g-C}\le1,\qquad
                    r^{-h-2}+r^{b-h}<1+r^2 .                       \tag{1}
$$
This is the width test of RadixBand at length **one**. In particular it implies the width-one inequality at every possible minimum of the $c_i$. As in [FullBand, Section 1](FullBand.md), strict support at the first unit line applies, and the near passages at $a_+$ give $a_i\le a_+$. Sections 2–3 of RadixBand give the first-cell and delayed bounds on every orbit. At a last hold entering orbit $i$ at or after $(j+C-a_i)Q$, in the notation of [EntranceChain](EntranceChain.md), the right width $a_i-c_i+2$ suffices. Inequality (1) also proves (3) there and its exclusion (5) for block two when needed. The last two blocks do not require a longer string estimate.

Use Section 5 of EntranceChain with $J=N+2$. The hypotheses on placing the heights and on the two pre-hold observations are exactly the size bounds above and the first-cell estimates. The justification in [FullBand, Section 3](FullBand.md) applies on each orbit. It uses only these bounds and the existence of the supported records. If $N>1$, use the narrow right width $a_i-c_i$ at block $N+1$. Indeed it suffices to accept that entrance when the group before the last hold of $N+2$ passes. In that case the two observations on the preceding orbit leave only a polynomial height at the next cut in the late case. The remaining coefficient is at most $a_i-1$, yielding the narrow width by the last mass inequality of that section. The early case gives a left arrival at the chosen height. For $N=1$ use the broad width throughout.

For $1\le k<N$ put $j=k+2$. If a group $i$ can begin the string required in (5) of EntranceChain, then
$$
             M_{i-1}, M_i,\ldots,M_{i+k-2}>0 .
$$
Thus only for these possible strings take $F=M_{i-1}$ and let $e_j$ be zero at $j=N+1$ and two otherwise. Test a weight $0<z<1$ with
$$
 \begin{split}
     L_z z^{F-a_+}&\le1,\qquad L_z z^{a_+-d_i}\ge1,\\
          z^{d_i-C-j}+z^{b+d_i-a_+}
                         &< z^{d_i-d_{i+1}}+z^{e_j}.                \tag{2}
 \end{split}
$$

To verify its meaning, let $a=a_i$ be the unknown unit coefficient. On the pre-hold orbit $i$, $g_i\ge F$. By the first line the multiplier for digit mass increments at $C+j$ is at most $z^{a-C-j}$, as in FullBand, (3). Negative exponents use $a-c_i\le a_+-d_i$ and positive exponents use $g_i-a\ge F-a_+$. The higher exponents are covered by the checked inequality $\lfloor b^2/2\rfloor-\lceil b/3\rceil\ge2(F-a_+)$. The width at entry is at most $a-d_i+e_j$. The time to be excluded depends on the **following** group, so set $t=j+C-d_{i+1}$. A hit from that width by time $tQ+o(P)$ would require
$$
              z^{a-C-j}(1-z^t)+z^b\ \ge\ z^{a-d_i+e_j}.
$$
Multiply by $z^{d_i-a}$ and use $a\le a_+$. The result contradicts (2). Thus one weight and one pair of local floors cover every value of $a$. All hypotheses of the entrance theorem now hold, and its forbidden string would give $N$ consecutive failed fast tests. This proves the asserted sufficiency once the floor checks are supplied.

## 3. Increasing a floor only on the relevant group

Put $B=b^2$, $Q=b^3$, $M=b^4$. A phase class here is an index modulo $G_0=\gcd(\ell,M)$. Since $G_0\mid G$, it is a union of rotation orbits. All removals of high clock prefixes at multiples of $M$ preserve this class. The procedure below certifies $c_i\ge a+1$ on such a class at $-b/4\le a\le0$.

Take $H=6D$, $V=7D$ and the upper word of [ShortCarry, Section 1](ShortCarry.md) through time $M$. Start at the greatest admissible height at most $V$, restart up to $H$ and use the progression maximum $F^+$ of $F(x)=x+s_b(x)$. For $0\le x<M$ there is a convenient formula
$$
      F^+(x)=F(x)+D\,{\bf1}_{\{x\ge Q,\ x\bmod Q<D\}}.              \tag{3}
$$
Indeed within a layer of width $Q$ the map is nondecreasing on a progression of step $D$, since adding $D$ costs at most two carries. At the first point $pQ+v$, $0\le v<D$, of a new layer, the preceding point is $pQ+v-D$ and has image larger by $D$. This follows from the three low digits of $Q+v-D$, which are $D,D,v+1$. At the next point in the new layer the image has already increased by at least $D$. All earlier layers are too far away to contribute.

Check only the starting phases in the class. To skip portions of the word use a short test of length $B$ at a reference coefficient $a_0<a$, with the same restart and initial allowance, for **all** phases. Require all short inputs below $M$ and a final height at most $H$. This supplies a weak return to $V$ at every coefficient $a_0-\eta$, $\eta\ge0$. For $\eta<D$ subtract $\eta$ from the height on nonnegative translated portions, using $s_b(x+\eta)\le s_b(x)+\eta$ and the residue. For a translated input below zero a new translated output is at most $a_0-2$. For $\eta\ge D$, the interval up to $V$ is invariant by $F(x)\le V+D$ there. These comparisons work also for the progression maximum, since one may make the same argument for every candidate input. The peak on such a short cell is less than $M+D$.

At clock $jQ+kB$ the cell coefficient is $a-j-k$. When the incoming bound is at most $V$ and this coefficient is at most $a_0$, the remaining cells through the next multiple of $Q$ have the weak return. Resume at the largest admissible point at most $V$. If $a-j\le a_0$, all subsequent cells can be skipped except the last. Check that last one independently at $a-2D$ from $V$, with return to $H$. Thus explicitly computed cells stay below $M$, skipped ones stay below $M+D$, and the whole word returns to $H$.

This gives the floor assertion. In fact all inputs, including those in skipped cells, are below $b^5-D$, so the floor induction of ShortCarry applies. Its numerical requirements here are $V<b^2$ and $b^6/4+MH<b^6$. For precision, the first pivot is $b^6$. A first crossing after the initial $M$ clocks gives an excess at most $H$ and a nonzero time prefix which pays for the spatial digit. The verified word applies to each excess at all smaller coefficients by the same translation. At larger floors the induction uses clock lengths $b^{2m+1}$ with $m\ge6$, all multiples of $M$. The phase is therefore in the same class throughout. This proves a linear bound for every entry height.

## 4. Calculation and conclusion

The [driver](verify_suffix_entrance.py) enumerates the cycles and uses [ordered potentials](../comparison/verify_ordered_charge.c), [the two-digit bounds](../comparison/verify_digit_witness.c) and [the inverse test](verify_radix_band.c) to generate the input to Section 2. Starting at the common floor it increases the proposed floors until (1) holds, then reads possible strings in order of decreasing length. On failure of (2) it raises the smaller of the two involved floors by one, taking the first on a tie. It rechecks all inequalities at the final proposals and runs the [group word](group_floors.c) at every raised floor. The test would fail if any proposed bound were unavailable. All accepted weights are verified with exact rational powers.

The enumeration gives 742 cycles, 2,618 rotation orbits and 1,574 possible strings tested in (2). It requires seven additional class bounds spread over four cycles. The additional long tests and their short references use 27,250 cells of $b^2$ inputs in all. In particular the program has no input list of exceptional cycles. This proves the theorem. $\square$

Run the following command in this directory with Python 3.10 or later, assertions enabled and a C11 compiler.

```text
python -B verify_suffix_entrance.py
```

The option `--reuse ORDERED UNIT` reads the two full baseline outputs of RadixBand instead of regenerating them. It still performs the inverse checks, the weight tests, and the additional floor checks.
