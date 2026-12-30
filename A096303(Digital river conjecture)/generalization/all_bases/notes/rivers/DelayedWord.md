# A quadratic delay for the last hold

Fix $b\ge2$, $D=b-1$, $s=s_b$. Use nonnegative exact portions on consecutive clocks,
$$
                x(t+1)=x(t)+s(x(t))+a-s(t).
$$
If phases are restricted, write $x(t)-t+a-1\equiv 2^t p\pmod D$. Assume the allowed set of $p$ is preserved by $p\mapsto 2^T p$ for every $T$ divisible by $b^{q_0}$, for some fixed $q_0$. This includes the groups in [EntranceChain](EntranceChain.md).

**Theorem.** Suppose $d\le D$ is integral and, for all coefficients through $d-1$, every allowed portion with initial height $X$ ends at height at most $K(X+1)$. There exist positive integers $U,L$ such that for every $a\le d$ an allowed portion with initial height at most $F$ and initial clock at least $U(F+1)^2$ has

* every height at most $L(F+1)$,
* fewer than $2U(F+1)^2$ steps.

The [Lean proof](../../lean/Classification/General/DelayedWord.lean) uses a partial block and the next full block. In particular the late-hold argument does not require a sharp threshold for the delay or any claim about the first growing coefficient.

## Proof

Take $K\ge1$ integral, $L=K^2+K+1$ and $U=b^3(L+b^{q_0})^2$. Take $q$ with
$$
       b^{q-1}\le L(F+1)+b^{q_0}<b^q .
$$
Then $q>q_0$ and the word length $W=b^{2q+1}$ satisfies $W\le U(F+1)^2$. The portion starts after at least one full word.

On every piece with input clocks in $[T,T+W)$ for $T$ a positive multiple of $W$, remove $T$ from time. The coefficient becomes $a-s(T)\le d-1$. The relation $T\equiv s(T)\pmod D$ rotates the phase to $2^T p$, an allowed phase. Apply the hypothesis up to any output, including the output at $T+W$. In the first partial word this gives height at most $K(F+1)$. In the next word it gives at most
$$
             K\big(K(F+1)+1\big)\le L(F+1)<b^q.
$$

The second word cannot be completed. On its last $b^q$ clocks the nonzero prefix contributes at least one, and at least $q+1$ high digits of the local clock are equal to $D$. The digit sum of the state is at most $Dq$. Since $a\le D$, each of the last $b^q$ steps would decrease the state by at least one, starting below $b^q$. This contradicts nonnegativity at the last output. $\square$

## Use in the entrance argument

A linear peak bound at $d-1$ alone gives the premise in a checked group by [adding a clock prefix](../../lean/Classification/General/MatchedCells.lean). In block $j$ take $d$ from the group following the last hold. Translate time by $(C+j-d)Q$ on the last nonnegative portion. If the hold occurred later than $(C+j-d)Q+h^3$, this portion starts past $h^3$ and at height at most $bh$ for all sufficiently large $h$. It can start at a reset or after the last negative input. Now $U(bh+1)^2\le h^3+1$ for large $h$. The [uniform endpoint estimate](../../lean/Classification/General/LastMark.lean) is $O_b(h)$, and the [physical exit lemma](../../lean/Classification/General/LateTail.lean) puts the next entry near an endpoint.

This replaces the use of [ExactFloor (2)](../comparison/ExactFloor.md) for this particular implication. The much shorter onset and the assertions about near passages in that note have other uses.
