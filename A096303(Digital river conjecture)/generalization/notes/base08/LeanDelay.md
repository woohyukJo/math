# An integer potential for the octal delay

The delay hypothesis of [LeanUpper](LeanUpper.md) is proved for both labels in [OctalDelay](../../classification/lean/Classification/OctalDelay.lean). This proof constructs an explicit potential instead of computing an infinite family of minimum costs. All numerical inequalities used by Lean are on natural numbers.

## 1. The assertion

Write $s=s_8$, fix $a=1$ or $2$ and take $k\ge10$. Consider a nonnegative path satisfying
$$
 x_{i+1}+s(i)\le x_i+s(x_i)+a .
$$
Require $x_i-i+a-1$ modulo 7 in $\{1,2,4\}$ for $a=1$, or in $\{3,5,6\}$ for $a=2$. The formal path definition requires exact phase doubling, as is true on the paths in question. The cost estimate only uses the resulting membership at each step.

**Theorem.** Starting at any clock with $x_i\le8^{k-7}$, the path stays strictly below $8^k$ through clock $4097\cdot8^{k-5}$.

Put $r=22/25$, $Q=1/r$, $T=10000$, $D=25^7$, $R_j=22^j25^{7-j}$ for $0\le j\le7$, $S=\sum R_j$ and $L=S/D$. Define
$$
 W_k(x)=TD^k r^{s(x)},\qquad 0\le x<8^k.
$$
This is an integer. Call $\ell$ admissible when $\ell-1$ has the required comparison residue. We construct a nondecreasing integer potential $f_k$ with $f_k(0)=0$ and
$$
 f_k(y)-f_k(x)\le W_k(x)Q^\ell
 \quad (0\le x<y<8^k,\ y-x\le\ell,\ \ell\text{ admissible}). \tag{1}
$$
Lean writes $z\le wQ^\ell$ as $z22^\ell\le w25^\ell$. The basic cancellation and budget lemmas are in [OctalPay](../../classification/lean/Classification/OctalPay.lean) and [OctalPrice](../../classification/lean/Classification/OctalPrice.lean).

## 2. The three-digit certificate

Set $f_3(t)=D^3 b_t$. The two [packed tables](../../classification/lean/Classification/OctalCostData.lean) have 512 entries apiece, stored in 19-bit fields. They begin at zero and end at 371441 and 407048 respectively. One way to generate them is to let $g(j)$ be the least admissible length at least $j$ and take
$$
 b_y=\min_{0\le x<y}\{b_x+\lfloor T r^{s(x)-g(y-x)}\rfloor\}.
$$
The [independent script](verify_octal_cost_seed.py) regenerates the data using rational arithmetic. Lean verifies inequalities on the actual entries and requires no correctness assumption on the generator.

The [kernel checks](../../classification/lean/Classification/OctalCostCheck.lean) verify monotonicity and (1) at the farthest endpoint $\min(511,x+\ell)$ for admissible positive lengths below 64. For longer jumps use $407048D^3\le T22^{21}Q^{64}$. The [seed proof](../../classification/lean/Classification/OctalCostSeed.lean) also shows that every displacement has an admissible length at most three greater. In particular
$$
 f_k(t+1)-f_k(t)\le2W_k(t),\qquad f_k(t)\le2TD^k t
$$
whenever (1) holds, since $Q^4<2$.

## 3. Copying one more digit

At height $k$ use an allowance $E_k=D^k e_k$.

| $a$ | $e_3$ | $e_4$ | $e_5$ | $e_6$ | $e_7$ | $e_k$ for $k\ge8$ |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 37000 | 45000 | 54000 | 63000 | 70000 | $T(16k+128)$ |
| 2 | 35600 | 45000 | 54000 | 63000 | 70000 | $T(16k+128)$ |

For $V=8^k$, put $f_{k+1}(t)=D f_k(t)$ on the first copy. For $1\le j\le7$, $N=jV$, $0\le t<V$ put
$$
 f_{k+1}(N+t)=f_{k+1}(N-1)+R_j\max(0,f_k(t)-E_k).
$$
This is nondecreasing. Inside one copy (1) follows because trimming cannot increase an increment, and $W_{k+1}(N+t)=R_j W_k(t)$. In particular the normalized initial 512 values remain the original seed. See [OctalCostTile](../../classification/lean/Classification/OctalCostTile.lean).

The key [allowance estimate](../../classification/lean/Classification/OctalLoss.lean), whenever $\delta=f_k(t)-E_k>0$, is
$$
 t\ge2,\qquad \delta+Y_k Q^2\le Y_k Q^t,\qquad Y_k=T22^{7k}Q^2. \tag{2}
$$
For $3\le k\le7$ and $t<128$ this is checked on the seed. In the remaining cases $u=t-7k\ge64$ and $t\le8u$. Indeed if $k\ge8$ and $t\le8k+64$, the linear bound already gives $\delta\le0$. Use $Y_k Q^2\le TD^k$ and $16u+2\le Q^u$, the latter by induction from 64. This gives (2) since $Y_k Q^t\ge TD^k Q^u$.

Consider now $x<N\le y=N+t$ and put $d=N-x$. Prove (1) by strong induction on the output $y$. To reach $N-1$, a length at most $\min(\ell,d+2)$ suffices. For $d>1$ take the smaller of $\ell$ and any admissible length in $[d-1,d+2]$. For $d=1$ the preliminary cost is zero. The preliminary part therefore costs at most $W_{k+1}(x)Q^{d+2}$ and also at most $W_{k+1}(x)Q^\ell$. The latter bound handles a zero increment in the new copy.

For $\delta>0$, use $s(x)\le7k+j-1$ and $d\ge1$ to obtain $R_jY_k\le W_{k+1}(x)Q^d$. Hence (2) gives
$$
 R_j\delta\le W_{k+1}(x)Q^d(Q^t-Q^2).
$$
Adding the preliminary bound gives exactly the required budget since $d+t\le\ell$. This proves (1) at every larger scale. The [extension theorem](../../classification/lean/Classification/OctalCostExtend.lean) allows a jump to cross several copies.

## 4. Mass versus clock

With $B_k=f_k(8^k-1)$ the copying rule gives
$$
 B_{k+1}\ge S B_k-(S-D)E_k.
$$
Let $M_1=11387$, $M_2=12940$. Starting with $B_3$ and applying this recurrence five times verifies the following bound at $k=8$.
$$
 B_k\ge M_a D S^{k-1}+D^k T(16k+135).
$$
It propagates by $7(S-D)\ge16D$. See [OctalMass](../../classification/lean/Classification/OctalMass.lean).

Clip positions at $8^k-1$. For a positive increment of the clipped path the original input is below $8^k$. Its full possible jump $\ell=s(x_i)+a-s(i)$ is positive and admissible. By (1) the potential increment is at most $Q^a W_k(i)$. A nonpositive increment costs nothing. Summing the digit weights gives
$$
 \sum_{i<8^k} W_k(i)=TS^k,\quad
 \sum_{i<4097\cdot8^{k-5}}W_k(i)=DT S^{k-1}+R_1 D^4 T S^{k-5}.
$$
The initial potential is at most $2D^7 T S^{k-7}$ by single increments. After multiplying by $r^a$ and dividing by $D S^{k-1}$ the total available amount is at most
$$
 T\left(1+r/L^4+2r^a/L^6\right)<r^a M_a.
$$
This strict comparison is verified with integers in [OctalClockCost](../../classification/lean/Classification/OctalClockCost.lean). It excludes reaching even the last clipped position by the deadline and proves the theorem.

The resulting reduction `Octal.fromEntries` still requires the first three block transfers for each label. No delay hypothesis remains.
