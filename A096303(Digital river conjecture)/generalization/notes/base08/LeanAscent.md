# Aligned exits in base eight with a 64-step local test

This note concerns the **lower** estimate in [EightExit](EightExit.md) and [EightGate](EightGate.md). Use the comparison
$$
 v_{i+1}=v_i+s_8(v_i)+c-s_8(i).
$$
Write $a=1$ or $2$, $c=a$ or $a+1$. The allowed residues of $v_i-i+c-1$ modulo 7 are $(1,2,4)$ for $a=1$ and $(3,6,5)$ for $a=2$. This membership is preserved as long as the comparison stays nonnegative.

The waiting hypothesis below has now been verified in [LeanWait](LeanWait.md). The [Lean theorem](../../classification/lean/Classification/OctalAdvance.lean) gives the following implication. Assume the waiting bound of Section 4 for orders at least four. From any permitted start at clock 0 or 1, or at clock 2 with $v_2\ge10$ or $c=a+1$, every positive multiple $E$ of 64 is attained or exceeded by clock $E$, with no negative values up to that hit. The lower estimate alone does not restrict the clock of an early hit.

## 1. Local exits

Let $C$ be a multiple of 64. Write $i=C+j$ and $v_i=C+x$. For $0\le j,x<64$ the ordinary rule holds on the local variables, as both digit sums lose $s_8(C)$. At $C>0$ put $K=s_8(C-1)+1-s_8(C)=7\nu_8(C)$. If an output is $C-1-r$ at local clock $t$ with $0\le r<64$, the following excess above $C$ is
$$
 K+c-2-r-s_8(r)-s_8(t).
$$

Use the threshold 4 through local clock 9 and 12 through local clock 17. At or above this threshold every admissible input reaches 64 by local clock 64 without going negative. For a fixed clock the least input at or above threshold with any prescribed residue is less than 19. The function $x+s_8(x)$ is nondecreasing along each residue class modulo 7 below 64. Compare with that least input until the larger one exits. The residue agreement persists under each step.

The remaining tests start below threshold through clock 9. The starting conditions at $C=0$ exclude any negative exit. At a positive boundary a negative exit must have $t+1\le17$ and the displayed excess at least the threshold for $t+1$. For starts through clock 3 the check uses $K=14$. For starts at clocks 4 through 9 it uses $K=21$. A larger actual $K$ only increases the restored height, and divisibility of $K$ by 7 preserves the required label. As the restored input is now above threshold, no second repair is needed.

See the [kernel calculation](../../classification/lean/Classification/OctalAscendCheck.lean), [monotone comparison](../../classification/lean/Classification/OctalTrial.lean), [boundary identities](../../classification/lean/Classification/OctalBoundary.lean) and [lifting proof](../../classification/lean/Classification/OctalAscent.lean).

## 2. Early arrivals and the choice of a boundary

Suppose $i<C\le v_i$ and $64\mid C$. Take the highest differing digit $m$ of $i$ and $v_i$, numbered from zero. Then $m\ge2$. Put
$$
 B=(\lfloor i/8^m\rfloor+1)8^m,\qquad j=B-1-i .
$$
The common higher prefix gives $0\le j<8^m$, $B\le v_i$, $\nu_8(B)=m$ and $s_8(B)\le s_8(v_i)$. These facts are proved in [OctalHighest](../../classification/lean/Classification/OctalHighest.lean).

A wait must take **at least one actual step**. We can change the boundary at each early arrival because the clock strictly increases. This avoids any requirement that the new boundary be higher than a previously chosen one.

## 3. The small orders

Write $K=7m$ and $F(r)=r+s_8(r)$. The first deficit below $B$ is at most $K-2-c-s_8(j)$. If already below with deficit $r=B-1-v_i$, the next deficit is $F(r)-c-s_8(j)$. Both estimates include the digit cost of the current clock. It is important that a fresh fall pays this cost too.

For $m=2,3$ set $N=8^m$, $f(N)=0$ and compute downwards
$$
 G(y)=9\lfloor y/8\rfloor+\max(5,2(y\bmod8)),\qquad
 f(j)=\max(0,\max(K-2,G(f(j+1)))-1-s_8(j)).
$$
For $0\le r\le y<64$, $F(r)\le G(y)$ by splitting at the last multiple of 8. The checked maxima of $f$ are 18 and 49 respectively. At clock $B+t$ the next deficit is $F(r)-K+1-c+s_8(t)$. Starting with the two maxima, upper bounds until the deficit becomes negative are
$$
 18,9,1,-7\quad\text{and}\quad49,38,28,16,5,-7 .
$$
Thus a return occurs no later than $B+3$ or $B+5$ respectively. Earlier returns before clock $B$ are allowed. The [ceiling verifier](../../classification/lean/Classification/OctalCeiling.lean) and [return proof](../../classification/lean/Classification/OctalFall.lean) cover arbitrary clock prefixes.

## 4. Global progress

The remaining waiting hypothesis in this reduction is called `LargeFall c`. Under the conditions of Section 2 with $m\ge4$, require a return to a value at least $B$ at some clock strictly after the falling input and at most $B+9$. The order-two and order-three bounds were proved separately.

An early arrival invokes the waiting argument. An arrival on time or within the allowed delay applies the local test, unless the next boundary was already reached. In that case switch directly to waiting for that boundary. If the value is below $E$, the next clock obtained this way is at most $E$ by divisibility by 64. Induction on the remaining clock time proves the stated implication. The separate upper estimate in [LeanWindow](LeanWindow.md) is still required.
