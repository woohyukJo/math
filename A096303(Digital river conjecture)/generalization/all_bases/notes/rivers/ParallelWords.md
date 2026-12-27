# Prescribing a word at spacing at most a squared logarithm

Use [PhaseWords](PhaseWords.md) at a sufficiently large fixed $b$, a fixed external drift $e$, and one nonzero label $\mathcal R$ of period $\ell$. Write $D=b-1$, let $m$ be its odd part, and use $s=s_b$, $F(x)=x+s(x)$. Keep a single input residue $a\bmod D$ with $a+e\bmod m$ on $\mathcal R$.

**Theorem (hand proof candidate).** In (1) of PhaseWords one may take
$$
                      \boxed{\quad g_t=O_b(\log^2(2+t)).\quad}       \tag{1}
$$
The progression has $t$ sites of the same prescribed residue and its positive step $g_t$ is chosen before the word. The finite version with prescribed earlier targets and a bound on the meeting location holds as well. In particular if a finite-valued invariant of the river takes two values on the label, the number $p(L)$ of length-$L$ words along **any one** of these progressions of step $D$ satisfies
$$
                      \log p(L)\gg_b L/\log^2(2+L).                 \tag{2}
$$
The upper bound $\log p(L)=o(L)$ is unchanged. The two bounds still allow a nonconstant invariant.

The difficulty with the assignment one site at a time in PhaseWords was keeping the unassigned sites apart for a linear number of updates. We will use the same carry at all live groups, dividing each in half. While doing this we store one high digit per division. A further translation reads all the high digits into a much larger spacing on the low part. A second sequence of carries removes the high digits.

## 1. The integer calculation

We work inside the program of [LocalTargets, Section 3](LocalTargets.md). Before assigning the corrections, a free step on a residual $y$ has the form
$$
                y\longmapsto F(y)+\delta+T,\qquad T\in D\mathbb Z,   \tag{3}
$$
where $\delta\in[0,D)$ is fixed. Every translation is the same for all sites. The input to each step must stay nonnegative. We will use free consecutive pairs, with only $O_b(1)$ unused steps between pairs. This is possible among the indices $j>b^q+1$ of that note: in decreasing order take disjoint pairs avoiding multiples of $b$ in each group of $b$ consecutive integers. Leave all other translations zero here. The number $N=b^{q+1}-1$ of steps can be taken to be $O_b(t)$, allowing also the assignments after our construction.

As in PhaseWords use at most $\ell^\ell$ copies to prepare every assignment of bounded representatives to the named target slots. Pad the total number of sites to $n=2^r$ with $r\ge1$ and $n=O_b(t)$, assigning any allowed target to the padding. Use $N=O_b(n)$ with enough pairs for all the sites and $2r+1$ preliminary pairs. The gaps before and between these preliminary pairs have bounded length. Take
$$
        G=2D\lceil C_b(r+1)^2\rceil,\qquad M=D(n+1)^{10}
$$
for a sufficiently large constant $C_b$. We may assume $n$ sufficiently large at fixed base by a fixed initial padding. For $0\le i<n$ use initial residual
$$
                       y_i=(i+1)G+c_0 ,
$$
where $c_0\in[0,D)$ is chosen to give $R_i=y_i+1$ the congruence of LocalTargets. These correspond to physical positions $X-NW-R_i$ in **decreasing** order. Reverse the order of the sites within a copy when prescribing the word.

Choose integers $p_r>100nM$ and
$$
                    p_{j-1}>2 b^{p_j}+100nM\qquad(2\le j\le r),
                  \qquad V_j=D b^{p_j}.
$$
These numbers can be extremely large. They are fixed before the drift $d$ of LocalTargets tends to infinity. Only the **initial** spacing in (1) is bounded by a squared logarithm.

## 2. Recording an index one bit at a time

Before pair $j$ put $l=n/2^{j-1}$. We maintain residuals of the form $H+x$, where $H$ is a sum of a subset of $V_1,\ldots,V_{j-1}$, and
$$
                  x=(n-l+1+(i\bmod l))G+\text{error}.              \tag{4}
$$
All errors through this part will be less than $G/4$ in absolute value, including at the threshold test. Initially $H=0$. Set
$$
   w=lG/2,\quad a_*=(n-l/2)G+G/2,\quad
   \lambda=b^{p_j}+w/D,\quad B=b^\lambda .
$$
Both $a_*$ and $w$ are multiples of $D$. Use the two translations
$$
                         B-1-a_*,\qquad -B+1+a_* .
$$
Write $c=s(H)$ and $u=F(x)+c+\delta$. After the first update the state is $H+B-1-a_*+u$. The digit in position $\lambda$ and its adjoining low part lie strictly below the previous high digits. For $u\le a_*$ the intermediate low number is $B-1-(a_*-u)$ and its digit sum is $D\lambda-s(a_*-u)$. For $u>a_*$ it has the form $B+(u-1-a_*)$. After the second update the result is
$$
   \begin{cases}
    H+V_j+w+u+c+\delta-s(a_*-u),&u\le a_*,\\
    H+u+c+\delta+1+s(u-1-a_*),&u>a_* .
   \end{cases}                                                      \tag{5}
$$
Thus the lower half of each group receives $V_j+w$ and the upper half keeps its location, up to the errors. Replacing $l$ by $l/2$ in (4) describes both groups.

To verify the accumulated error, every high digit sum is at most $Dr$, the low inputs and the arguments of the two small digit sums in (5) are $O(nG)$, and each pair or unused step costs $O_b(r+1+\log(2+C_b))$ in the error. There are $O_b(r+1)$ steps through this part. Choose $C_b$ so that their sum is less than $G/4$, also including $c_0$ and the first update at every test. The bounds follow inductively: the threshold lies exactly halfway between the intended middle values, so $u\le a_*$ occurs precisely for $i\bmod l<l/2$. In particular all residuals are positive. The weight $D\lambda=V_j+w$ has been kept separate from the error estimate.

At the end $x=nG+O(G)$ and
$$
                    H=\sum_{j=1}^r \sigma_j V_j,\qquad
                    i=\sum_{j=1}^r(1-\sigma_j)2^{r-j}.             \tag{6}
$$
Here the bits $\sigma_j$ refer to the site in question.

## 3. Moving the bits into the low part

Use the free pair with translations $A,-A+M$, where
$$
                     h_j=(M/D)2^{r-j},\qquad
                  A=\sum_{j=1}^r (b^{h_j}-1)b^{p_j}.
$$
These are multiples of $D$. All indicated digit intervals are disjoint, with room for an extra digit above each. The high part in the intermediate sum has
$$
                    s(H+A)=\sum_{j=1}^r
                       \begin{cases}
                          D h_j,&\sigma_j=0,\\
                          D,&\sigma_j=1 .
                       \end{cases}
$$
Indeed $b^{h_j}-1+D=b^{h_j}+D-1$. The low part of the first update is still $O(nG)$, strictly below $b^{p_r}$. After canceling $A$ the result is therefore $H+x$ with
$$
                        x=(i+1)M+O_b(nG) .                           \tag{7}
$$
This places the index in the low part while the large digits of (6) are still present.

## 4. Removing all the large digits

Proceed through $j=r,\ldots,1$ in this order. Write the current state as $H'+\sigma_j V_j+x$, with $H'$ containing only digits at positions $p_l$ with $l<j$. Put
$$
     a_*=4nM,\quad \lambda=b^{p_j}+p_j,\quad B=b^\lambda,\qquad
              c=s(H'),\qquad u=F(x)+c+\sigma_jD+\delta .
$$
Use the two translations
$$
                    B-1-a_*,\qquad -B+1+a_*-V_j-Dp_j .
$$
Again these are multiples of $D$. We have $0\le a_*-u<b^{p_j}$ by (7) for large $n$. If $\sigma_j=0$, the digit sum below $H'$ at the intermediate step is $D\lambda-s(a_*-u)$. If $\sigma_j=1$, it is
$$
        1+s(V_j-1-(a_*-u))=D+Dp_j-s(a_*-u).
$$
Consequently the next state is exactly
$$
                   H'+u+c+\delta+\sigma_jD-s(a_*-u).               \tag{8}
$$
The extra $p_j$ in the exponent $\lambda$ cancels the contribution of the lower $p_j$ digits in the second case. Each pair, including any bounded number of preceding idle steps, changes the low part by $O_b(\log n)$ since $H'$ has at most $r$ digits of weight $D$ and $a_*$ is polynomial in $n$. Thus (7) persists, and all inputs including the intermediate ones remain positive. The spacing of the $p_j$ verifies every use of an unchanged higher part in (5) and (8).

After (8) at $j=1$ the $n$ states are $(i+1)M+O_b(nG)$ with no higher digits. Each of them can now be assigned individually by the minimum procedure of LocalTargets. While unassigned it incurs at most $O_b(N\log(nM))=o(M)$ further error, exactly as in [PhaseWords, Section 1](PhaseWords.md). Therefore no two unassigned sites tie. This use of (3) with large translations does not change the prescribed initial phase: all translations are multiples of $D$ and $y+\delta\bmod D$ doubles at each step. The preliminary translations are fixed at each $n$, so their maximum fits the size bounds of LocalTargets for all sufficiently large choices of the inner drift. It is the number of requested sites that is held fixed in that last limit.

The phase correction and physical realization in LocalTargets complete (1). In the lower bound of PhaseWords, use $t$ of order $L/\log^2(2+L)$ since $1+(t-1)G/D\le L$ with a sufficiently small fixed factor. Distinct binary choices already give $2^t$ different contiguous words. This proves (2). $\square$

The [checks](verify_parallel_words.py) use ordinary integers for the two alternatives of each carry and for the simultaneous reading of the bits. They also follow the low coordinates and the high digit indicators through longer strings without expanding the towers.
