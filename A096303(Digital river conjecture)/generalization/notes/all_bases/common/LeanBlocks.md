# From four local passages to one meeting class

**Lean status.** The reduction below is proved in [Gate](../../../classification/lean/Classification/Gate.lean), [Carry](../../../classification/lean/Classification/Carry.lean) and [Chain](../../../classification/lean/Classification/Chain.lean). The existence of the local paths is a separate hypothesis. The [application theorems](../../../classification/lean/Classification/Reduction.lean) display the remaining hypotheses for each radix.

## 1. Aligning the initial residues

Write $T_e(x)=x+s_b(x)+e$ and $b-1=2^\alpha m$ with $m$ odd. Every step doubles the shifted residue $x+e$ modulo $b-1$. Thus meeting implies intersection of the two doubling orbits modulo $m$. Conversely, if the orbits intersect after $i,j$ doublings, then the shifted residues after $i+\alpha,j+\alpha$ steps agree modulo $b-1$. This follows by multiplying the original congruence by $2^\alpha$. These later starts remain permitted. The zero-class theorem covers the case of residue zero. Hence it is necessary and sufficient to prove meeting for every pair with identical nonzero shifted residue modulo $b-1$. See [equalResidue_iff](../../../classification/lean/Classification/Cycles.lean).

An arrival at a distant boundary may take different numbers of steps on the two paths. Thus the reduction at the initial time does not identify their entry phases.

## 2. Statement in local coordinates

The Lean implementation here reuses the radix library for $6\le b\le16$. Put $D=b-1$, $P=b^h$, $H=Dh$, $B=P^2$. Fix a label function on residues modulo $m$ that is invariant under doubling and separates doubling cycles, a desired label $c$, a drift $e$ and a terminal coefficient $a$.

Suppose that for arbitrarily large $h$ there are $d>e$, $\tau\ge1$ and $0\le J<B$ such that
$$
 P\ge61,\qquad d+D\tau+H+a=P+1 .
$$
Write $d_j=P-H-a-j$. Consider every $0\le u\le P+H$ for which $u+d_3$ has label $c$ and is a doubled residue modulo $D$. Assume these four passages and one final hit hold for each such $u$.

* Begin with $u_3=u$. For $j=3,2,1,0$ in that order, run $T_{d_j}$ from $u_j$ to the first output $B+u_{j-1}$ across $B$. In particular the last input is strictly below $B$.
* Under $T_d$, the resulting $u_{-1}$ reaches $J$.

Then all permitted starts of label $c$ meet. The passage times may differ. In Lean the upper bound on $J$ is part of each path. For radix seven, a doubled residue with nonzero label is necessarily 2 or 4 modulo 6.

## 3. Placement and entry

Let $N$ consist of $d-e$ copies of the digit 1 and put $M=Nb^\tau-1$. The digit sum of $N-1$ is $d-e-1$. For $0\le j\le4$, complementation in the trailing $\tau$ digits gives
$$
 s_b(M-j)=d-e-1+D\tau-j,\qquad e+s_b(M-j)=d_j .
$$
Also $e+s_b(M+1)=d$. This choice gives an explicit bound on prefix length.

Take any prescribed starts at most $h$. They lie below $(M-4)B$. Below that cutoff all numbers have at most $d-e+\tau+2h$ digits, so each step has size at most
$$
 D(d-e+\tau+2h)+e\le61P\le B .
$$
Indeed $d,\tau,h,e\le P$ and $D\le15$. The first crossing lands inside the preliminary block of prefix $M-4$. There the step size is at most $d_4+2H\le P+H$. The next crossing therefore enters the block of prefix $M-3$ with an allowed offset. It has taken at least one step, so the shifted residue is doubled. Subtracting the prefix and adding its digit sum to the drift preserves the shifted residue modulo $D$.

## 4. Lifting the passages

For all $0\le t<B$ one has
$$
 T_e(qB+t)=qB+T_{e+s_b(q)}(t).
$$
Use this identity up to and including the last input before a crossing. Its output $qB+(B+v)$ equals $(q+1)B+v$. No identity for an input $t\ge B$ is needed. The four passages now lead to the block of prefix $M+1$. Since the final hit is below $B$ and the iterates are nondecreasing, it lifts to $(M+1)B+J$. Choosing one sufficiently large $h$ for any two prescribed starts proves the assertion.

The local hypotheses correspond to [base seven](../../base07/SevenMeeting.md), the two octal labels in [EightCycle](../../base08/EightCycle.md) and [EightMeeting](../../base08/EightMeeting.md), and the units in [DecimalMeeting](../../base10/DecimalMeeting.md). The remaining decimal label $(3,6)$ and the nonzero label in radix six have different proofs.
