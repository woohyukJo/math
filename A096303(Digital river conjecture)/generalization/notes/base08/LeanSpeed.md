# The speed-eight comparison and the first early repeat

The [Lean proof](../../classification/lean/Classification/OctalBurst.lean) discharges the Burst hypothesis of [LeanGate](LeanGate.md). The comparison does not require a phase condition. Throughout this note $s=s_8$ and $F(x)=x+s(x)$.

## 1. A line with slope eight

**Theorem.** Let $c\ge8$, $T=8^k$, $k\ge3$. Start the comparison $x'=F(x)+c-s(i)$ with any $x\ge0$ at a clock $0\le i\le9$. Some clock $j\le T$ has a value at least $8T$, and all values through this hit are nonnegative.

First catch the line $x=8i$. For $i=0$ we already have the claim about the line. For starts at clocks 1 through 9, the kernel checks the scalar lower update
$$
 u'=\min_{u\le t\le u+28}F(t)+8-s(i)
$$
from zero until $u\ge8i$. While $u<8i$ and $i\le90$, $s(u)\le28$, so no larger input can give a smaller output. The line is reached by clock 90, and by clock 10 if the initial clock is at most 1. This [finite argument](../../classification/lean/Classification/OctalCatch.lean) also works in coordinates shifted by $(C,8C)$ if the clock prefix has room for the test. Until the line is recovered the position suffix is less than eight times the clock suffix.

Suppose next that $8i\le x<8T$. If $i$ and $\lfloor x/8\rfloor$ are in the same 64-block then one step preserves the inequality. Indeed a units difference alone is harmless, and a quotient increase of one can lose at most six units of digit sum in this block. A larger quotient difference supplies at least 16 units of slack against two digits of clock cost.

Otherwise take the highest differing digit $m\ge2$ of $i$ and $\lfloor x/8\rfloor$. Set $C=(\lfloor i/8^m\rfloor+1)8^m$, so that
$$
 0<C-i\le8^m,\qquad 8C\le x,\qquad s(C)\le s(x),\qquad C+8^m\le T .
$$
The last inequality follows from $C<T$ and divisibility of both numbers by $8^m$. A wait, proved below, returns to $8C$ or higher at a clock strictly after $i$ and at most $C+9$. At order two it returns by $C+1$. If necessary, apply the finite line test at the translated origin. The available clock length is at least 64 for order two and at least 512 otherwise. Hence there is a new point on or above the line by clock $T$. Each such passage strictly increases the clock. Induction on $T-i$ proves [the speed theorem](../../classification/lean/Classification/OctalSpeed.lean).

## 2. Waiting with distinct clock and position boundaries

Use clock boundary $C$ and position threshold $B=8C$. Put $K=7m$. Write $j=C-1-i$ at the falling input. The first deficit $B-1-x'$ is at most $K-2-c-s(j)$. Below $B$, the next deficit from $r=B-1-x$ before clock $C$ is $F(r)-c-7-s(j)$. These inequalities follow from $s(B-1)=s(C-1)+7$.

The [reverse ceilings](../../classification/lean/Classification/OctalControl.lean) from [LeanAscent](LeanAscent.md) and [LeanWait](LeanWait.md) give bounds $r\le V<8^m$, $s(r)\le S$ with
$$
 V+9S<9K.
$$
For $m=2$ one may use $V=18$, $S=9$, so $V+S<28$. Starting at clock $C+t$, a remaining deficit obeys
$$
 r'=F(r)-K-6-c+s(t).
$$
For $0\le t\le8$ this decreases the deficit by at least $K-S$ per step. At order two the first step already makes it negative. Earlier returns, even before clock $C$, are allowed. The [paired boundary lemma](../../classification/lean/Classification/OctalPair.lean) gives the exact nonnegative path and a strictly later return time.

## 3. Application to the penultimate block

Write $P=8^h$, $H=7h$, $Q=P/8$, $h\ge64$. For $a=1,2$ the coefficient is now $a+1$. Start at clock zero with $x\ge7Q-7H-1$. While $x<7Q$, put $r=7Q-1-x$. For $r\le49h$ one has $s(r)\le h$, since $49h<8^{\lfloor h/7\rfloor}$. Complementation gives $s(x)=7h-1-s(r)$. Through the first nine steps the increase is at least $6h-8$. Since $9(6h-8)\ge49h+1$, the threshold $7Q$ is reached by clock 9.

Above $7Q$ subtract that prefix from the position, giving coefficient $a+8$. The speed theorem with $T=P/64$ supplies the remaining $Q$ by clock $T$. Only inputs before the first hit require the suffix identity. Thus the comparison reaches $P$ by clock $P/64$, and the corresponding physical row repeats early.

The [reduction after Burst](../../classification/lean/Classification/OctalAfterBurst.lean) assumes FirstTwo, GateDelay and Relaunch for each cycle. [LeanRestart](LeanRestart.md) subsequently establishes Relaunch.
