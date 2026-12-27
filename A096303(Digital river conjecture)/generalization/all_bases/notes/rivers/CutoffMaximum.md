# The last cutoff with at most a given number of components

[Willie Wong's discussion on MathOverflow](https://mathoverflow.net/questions/385747/convergence-of-rivers-of-numbers/516539#516539) distinguishes two questions about the decimal digital river. One may allow all future meeting times, or require the starts and the meeting point to be at most the same number $N$. For the second question, [Max Alekseyev's addendum](https://mathoverflow.net/questions/385747/convergence-of-rivers-of-numbers/516545#516545) proves divergence of the component count in base ten by counting the vertices whose next step leaves the interval. The digit complement is also used in [Alekseyev and Sloane, *On Kaprekar's Junction Numbers*](https://arxiv.org/abs/2112.14365).

We obtain an **exact inverse** in every base. We also quantify the lower envelope separately on every doubling label. These are hand arguments about a finite graph. They imply no failure of the unrestricted digital river conjecture.

## 1. Statement

Let $b\ge2$, $D=b-1$, $s=s_b$ and $F(x)=x+s(x)$. With drift zero, let $E_b(N)$ be the number of equivalence classes of $1,\ldots,N$ under meeting at a point at most $N$, with possibly different numbers of steps. Set $E_b(0)=0$.

**Theorem.** The last cutoff $L_k$ with $E_b(L_k)\le k$ is given by
$$
 \boxed{\qquad L_0=0,\qquad
        L_k=L_{k-1}+1+b^{\lfloor(L_{k-1}+2)/D\rfloor}\quad(k\ge1).
          \qquad}                                                  \tag{1}
$$
At $L_k$ there are exactly $k$ components, with last vertices the consecutive integers $L_k-k+1,\ldots,L_k$. In particular for every $X\ge1$,
$$
       \min_{N\ge X} E_b(N)=\min\{k:L_k\ge X\}
                               =\log_b^*X+O_b(1).                    \tag{2}
$$
Here $B_0=1$, $B_{i+1}=b^{B_i}$ and $\log_b^*X$ is the least $i$ with $X\le B_i$.

For example in base ten the last cutoffs are
$$
 \begin{array}{c|rrrrrrrr}
           k&0&1&2&3&4&5&6&7\\ \hline
          L_k&0&2&4&6&8&19&120&10^{13}+121.
 \end{array}
$$
The count can decrease as $N$ increases. Formula (1) concerns its **last** occurrence at or below a prescribed bound.

Use any integer drift $e\ge0$, permit $0\le x\le N$ with $x+e>0$, and write $E_{b,e}(N)$ for the analogous count with $T_e(x)=F(x)+e$. For $N\ge e$,
$$
                          E_{b,e}(N)=e+E_b(N-e).                     \tag{3}
$$
For $0\le N<e$ the count is $N+1$. Thus for $k\ge e$ the last cutoff is $e+L_{k-e}$.

Let $m$ be the odd part of $D$ and let $\mathcal R$ be a doubling cycle of length $\ell$ modulo $m$. Count only starts with $x+e\bmod m\in\mathcal R$, writing $E_{b,e,\mathcal R}(N)$. Then
$$
 \boxed{\quad \min_{N\ge e+X} E_{b,e,\mathcal R}(N)
                =\frac{\ell}{m}\big(e+\log_b^*X\big)+O_b(1).\quad}   \tag{4}
$$
The same cutoffs $e+L_k$ give the upper bounds simultaneously for every label. Even when the unrestricted river has only one meeting class on the label, (4) tends to infinity at fixed drift.

## 2. Deleting a leading unit

Every permitted step is strictly increasing. Each trajectory in the truncated graph has a unique last vertex, and two starts have the same last vertex if and only if they meet by $N$. Thus, extending the zero-drift count to $x=0$ which never contributes,
$$
       E_b(N)=|\mathcal B(N)|,\qquad
                \mathcal B(N)=\{0\le x\le N:F(x)>N\}.
$$
This is the terminal-vertex observation in Alekseyev's answer. The same reasoning at drift $e$ gives (3): every vertex in $(N-e,N]$ contributes, and the others are tested against $N-e$.

For $N\ge1$ let $B=b^a$ be the largest power at most $N$ and write $N=B+r$, $0\le r<DB$. Allow $\mathcal B(-1)=\varnothing$. We have the disjoint decomposition
$$
 \boxed{\quad
  \mathcal B(N)=\{N\}\ \sqcup\ (B+\mathcal B(r-1))\
      \sqcup\ \{B-1-v:v\ge0,\ F(v)<Da-1-r\}.
     \quad}                                                        \tag{5}
$$
Indeed the top digit of $y<B D$ is at most $D-1$ in place $a$, so $F(B+y)=B+1+F(y)$. Below $B$ one has
$$
                 F(B-1-v)=B-1+Da-F(v)
$$
for $0\le v<B$. The inequality in the last set already forces $v<B$ since $Da\le B-1$. This includes $a=0$.

## 3. Proof of the exact maximum

We use induction in $k$ with the proposed numbers (1), which increase by at least two. If $k=0$ only the empty interval works. Suppose $N=B+r>0$ and $E_b(N)\le k$. Put $p=1+|\mathcal B(r-1)|$. By induction
$$
                1\le p\le k,\qquad r\le L_{p-1}+1 .
$$
Since $F(v)\le2v$, the last set of (5) has at least $\lceil (Da-1-r)/2\rceil$ elements when the argument is positive. It has at most $k-p$ elements. Hence
$$
     Da\le r+1+2(k-p)\le L_{p-1}+2+2(k-p)\le L_{k-1}+2.
$$
This bounds the exponent as in (1), and $r\le L_{k-1}+1$ gives $N\le L_k$.

Conversely take $a=\lfloor(L_{k-1}+2)/D\rfloor$, $r=L_{k-1}+1$. Then $r<D(a+1)\le Db^a$, so $B=b^a$ is a valid leading power and (5) applies. Its last set is empty because $Da\le r+1$. The other two sets give precisely the last $k$ integers by the induction hypothesis. This proves (1).

For an equivalent interpretation put $G(v)=\max_{0\le x\le v}F(x)$. The greatest $v$ with $G(v)-v\le k$ is exactly $L_k-k$. Indeed $G(v)\le v+k$ gives at most $k$ last vertices by cutoff $v+k$. Conversely the last-vertex description at $L_k$ gives $G(L_k-k)\le L_k$. Thus (1) is the translate by $k$ of [SparseBoundary, (2)](SparseBoundary.md), whose extremal calculation was for a one-step overshoot. Its tower comparison proves (2), since adding $k$ changes the iterated logarithm by at most a bounded amount. Another direct consequence is
$$
              \min_{N\ge X+k} E_b(N)\le k
                        \quad\Longleftrightarrow\quad
                         \exists v\ge X:\ G(v)\le v+k .              \tag{6}
$$
The two conditions need not agree at the very same cutoff before maximizing. For example in base two $E_2(9)=2$, but $F(7)=10$.

## 4. Counting fixed residues

We give the lower bound in (4) for an arbitrary nonempty subset $A$ of residues modulo any divisor $d$ of $D$. Write $\delta=|A|/d$. Let $C_A(N)$ count the members of $\mathcal B(N)$ whose residues belong to $A$. Our claim is
$$
                    C_A(N)\ge\delta\log_b^*N-O_b(1).               \tag{7}
$$
For the recursive step (5) let $h$ be the number of **counted** elements in its last set. They correspond exactly to $v\bmod d\in -A$ since $B\equiv1\bmod d$. There are at least $\delta n-d$ prescribed residues in the first $n$ nonnegative integers. By $F(v)\le2v$ this gives
$$
                   Da\le r+1+2h/\delta+2d/\delta .                 \tag{8}
$$
The recursive instance has cutoff $r-1$ and prescribed set $A-1$. Continue until the cutoff is zero or $-1$. Let $t$ count the steps and write $h_i$ for their respective $h$. The $t$ singleton terms from (5), restored to the original coordinates, are consecutive starting at $N$ and moving downwards. Thus
$$
                   C_A(N)\ge\delta t-d+\sum_i h_i .
$$

Here is an explicit tower bound accounting for all the $h_i$. Take $C=4+2d^2$ and define
$$
          W_0=0,\quad
          W_{j+1}=W_j+1+b^{\lfloor(W_j+C)/D\rfloor}.
$$
These numbers increase by at least two. A suffix of the recursion with remaining cost $j$, charging $1+\lfloor h_i/\delta\rfloor$ for each step, has cutoff at most $W_j$. To see this let $j'$ be the cost after the first step. By induction $r\le W_{j'}+1$, and (8) gives
$$
           Da\le W_{j'}+C+2\lfloor h/\delta\rfloor
                                  \le W_{j-1}+C .
$$
This bounds $B+r$ by $W_j$, proving the assertion including the two possible terminal cutoffs. Since $W_j+C\le B_{j+c_b}/2$ for a sufficiently large fixed $c_b$, we get $\log_b^*N\le j+O_b(1)$. For this tower inequality, enlarge $c_b$ to begin the induction and use $x/2+1+b^{x/2}\le b^x/2$ for large $x$. As $j\le t+\sum_i h_i/\delta$, this proves (7).

For $E_{b,e,\mathcal R}$ take $N\ge e+X$, $d=m$ and $A=\mathcal R-e$. The label of a position is preserved by every step, so on the part through $N-e$ the class count is $C_A(N-e)$. On $(N-e,N]$ there are $\delta e+O_b(1)$ additional last vertices. This proves the lower bound in (4). Take $N=e+L_k$ with $k$ minimal for $L_k\ge X$. The $k+e$ last vertices are consecutive, so every such count is $\delta(k+e)+O_b(1)$. Equation (2) proves the matching upper bound. $\square$

The [checks](verify_cutoff_maximum.py) count truncated classes by explicitly following finite orbits, compare the decomposition with a direct filter, and test the exact extrema and drift relation. See [Consecutive terminals](ConsecutiveTerminals.md) for the more restrictive question of how many adjacent vertices must leave together.
