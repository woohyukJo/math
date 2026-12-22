# Which phases can a sequence of row repetitions distinguish?

This note bounds the power of one particular method of proving coalescence. It gives no lower bound on the number of actual river classes beyond the modular obstruction.

Fix a doubling cycle $\mathcal R$ of length $\ell$ modulo the odd part of $b-1$. Let $\sigma$ denote multiplication by 2 on the cycle. Define
$$
 g=\prod_{p\mid b,\ p\ {\rm prime}}p^{v_p(\ell)},\qquad
 u=\ell/g .
$$
Thus $u$ is the largest divisor of $\ell$ coprime to $b$. The group
$$
 H=\langle \sigma^g\rangle
$$
acts freely on $\mathcal R$ with orbits of size $u$.

## 1. A restriction on successive relabelings

Consider a proof which starts with one representative per phase and moves them through a sequence of regions. At the end of each region use a common assigned row and relabel the phases by
$$
 f(r)=\sigma^{a(r)}r,\qquad r\in\mathcal R.
$$
A constant translation of the clock is allowed in $a$. The other contributions can include the numbers of repeated rows and skipped rows. Assume that each $a$ is constant modulo $\ell$ on each $H$-orbit. A later identification of equal phases is allowed. One can also use negative copies of the cycle as intermediate charts by conjugating with negation, which commutes with doubling.

**Proposition.** The number of distinct phases after any such composition is a positive multiple of $u$. Two distinct members of one original $H$-orbit remain distinct throughout.

**Proof.** For $h\in H$, $f(hr)=hf(r)$ by the hypothesis on $a$. This relation is preserved by composition. The image is therefore a union of $H$-orbits. If $f(hr)=f(r)$ then $hf(r)=f(r)$ and freeness implies $h=1$. This also works when a subsequent map is defined only on the current image. $\square$

For any step $q$ dividing a power of $b$ and all sufficiently large $n$ with $q\mid b^n$,
$$
 \langle\sigma^{b^n/q}\rangle=H .
$$
Indeed $\gcd(\ell,b^n/q)=g$ for those $n$. In particular a phase test which is unchanged by every sufficiently high aligned translation is constant on each $H$-orbit. Repeating a row on exactly the phases passing such a test satisfies the hypothesis. So does any decision made from a list of such test results.

## 2. Examples

| Base and label | $\ell$ | $u$ | Consequence for this method |
|---|---:|---:|---|
| Four, nonzero |2|1|A repetition rule can distinguish both phases. |
| Six, nonzero |4|1|There is no group obstruction here. The particular rule in [SixReduction](../../../base06/notes/SixReduction.md) still treats opposite residues alike. |
| Seven, nonzero |2|2|Every relabeling of the specified kind is a rotation. |
| Ten, $3,6$ |2|1|A rule selecting just one phase is possible. |
| Ten, units |6|3|The two orbits are $\{1,4,7\}$ and $\{2,5,8\}$. |

In the last line [DecimalPairs](../../../legacy/base10/DecimalPairs.md) reaches three representatives. The time difference for another meeting must distinguish two members of a single $H$-orbit. Changing to another fixed step dividing a power of ten cannot lower the count by this argument if the new timing rule still depends only on translation-invariant phase tests.

There are several qualifications. A numerical estimate which holds on an invariant set does not require the **actual** hitting times to be invariant on that set. One can use the position within a row or the entry history as additional data. Also, two separate proofs of intersections among the **same** representatives could give more than one equivalence relation. Taking their transitive closure is a different operation from composing relabelings. In particular this proposition neither separates the three decimal representatives nor proves that a method using aligned intervals must fail.
