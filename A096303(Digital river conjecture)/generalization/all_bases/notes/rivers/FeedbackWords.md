# Digit words with finite-state choices of the step

Let $b\ge 2$, $s=s_b$, $D=b-1$ and $B=b^l$, with $l\ge1$. A machine has a finite nonempty set $S$ of states. At an input $(a,x)$, with state $a$ and integer position $x\ge0$, the machine reads $z=x\bmod B$. For each pair $(a,z)$ it either stops or specifies a new state $\pi(a,z)$ and a nonnegative integer $\sigma(a,z)$. Its position update is
$$
 x'=x+s(x)+e+\sigma(a,z),\qquad e\in\mathbb N . \tag{1}
$$
The machine is fixed. Starts with $x+e=0$ are excluded.

**Theorem.** Suppose that from every state there exists some finite input word which makes the machine stop when the letters are supplied externally. Then every actual path of (1) stops. More precisely put
$$
 H=2+e+D\lceil\log_b(M+2)\rceil .
$$
For all sufficiently large $H$, no path from $x\le M$ in any initial state gets beyond $M+H^C$, with $C$ depending only on $b,l$ and the machine.

This extends [IndividualWords](IndividualWords.md) in the direction of state-dependent moves. The stopping words may differ between states and may depend on a recent observation. The theorem uses no probability law for a single actual orbit.

## 1. Programming the next few letters

Write $S_0$ for an upper bound on $\sigma$ and $n$ for a common upper bound on the lengths of the stopping words. In a block starting at a multiple of a sufficiently large power of $b$, let the effective drift be $d$ (the sum of $e$ and the prefix weight). Start at local offset $v$ with specified state. Stop immediately if required there. Otherwise the state after the first move is known and the difference between the new offset and $T_d(v)$ is known in $[0,S_0]$. These data do not depend on $d$.

Write $y_i=T_d^i(v)$ for the reference positions and $z_i$ for the signed differences of the machine positions from $y_i$. We can force any desired sequence of at most $n$ letters from the next input onwards, up to a stop, by prescribing the residues $y_i\bmod b^k$ for $1\le i\le n$. Take $k\ge l$ large enough that
$$
 2\big(S_0+n(Dk+S_0)\big)+2B+2<b^k.
$$
At step $i$, the known $z_i$ has magnitude at most $S_0+(i-1)(Dk+S_0)$. Prescribe $y_i\bmod b^k$ far enough from both ends of this digit block for $y_i$ and $y_i+z_i$ to stay in it, and with the desired residue of $y_i+z_i$ modulo $B$. If the machine continues then
$$
 z_{i+1}=z_i+s(y_i+z_i)-s(y_i)+\sigma(a_i,(y_i+z_i)\bmod B)
$$
is known from the chosen digits alone and satisfies the next bound. Complete unused letters of the reference word arbitrarily. Taking the stopping word for the state after the first move, the uniform estimate of [DigitSteering](DigitSteering.md) gives constants $L,\eta>0$ such that at least a fraction $\eta$ of any $L$ consecutive choices of drift in a progression of difference $D$ force a stop. This holds uniformly in $v$ and the state. The claim is used only within blocks having room for all these steps.

## 2. From one list of choices to the physical map

Use the construction in Sections 2–3 of IndividualWords with the following details. Take $k_0=\lceil 2\log_b H\rceil$, $t=\lceil 3\eta^{-1}\log(4|S|H)\rceil$ and $K=k_0+(2D+2)Lt+6$. Let $U b^K$ be the first multiple strictly above $M$, put $E=e+s(U)$, $d_0=E+2DLt+1$, and choose
$$
 k_i=k_{i-1}+\tau_i,\qquad d_i=d_{i-1}+1-D\tau_i,\qquad
 1\le\tau_i\le L\quad (1\le i\le t).
$$
Every step within these blocks has size bounded by $d_i+Dk_i+S_0<2H$ eventually. All block widths exceed $2H(n+2)$ and all origins are divisible by $b^k$. Begin in block one with all states and all offsets below $2H$. At each test the preceding fraction bound and averaging permit deletion of at least an $\eta$ fraction of the current list. Propagate surviving paths through the selected block until they stop or exit, retaining the actual state at exit. Fewer than one pair remains after $t$ tests.

The repunit construction with final length $d_t-E$ places these blocks, including the preceding block zero, strictly inside $[U b^K,(U+1)b^K)$. Any path from at most $M$ crossing this region has step lengths at most $H+O(\log H)<2H$ before entry, and therefore is covered by the list. Since $K=O(\log H)$ the asserted bound follows. $\square$

## 3. A recurrence consequence

For a machine without stops, a state visited infinitely often on an actual path sees every finite word of input letters starting there infinitely often. Here the state is taken **before** the first letter of a word.

Indeed, after a finite initial part, the visited states are exactly a set $S'$ of recurrent states. The directed graph restricted to transitions between them is strongly connected, since arbitrarily late visits of any one are followed by visits of any other. Stop on a transition leaving $S'$. Add finite memory to detect a specified word starting at the chosen recurrent state, stopping on its completion. From any reachable memory and state in $S'$ one can supply letters to reach the chosen state and then the specified word, or stop even earlier. This is a machine of the stated kind. The theorem applied after any sufficiently late time proves the claim. In particular the recurrent states form a closed class in the full graph, since every single letter occurs at each of them. The same argument gives a power-of-logarithm position gap on the tail for the chosen word.

The application to a pair of fixed drifts is given in [Brackets](Brackets.md).
