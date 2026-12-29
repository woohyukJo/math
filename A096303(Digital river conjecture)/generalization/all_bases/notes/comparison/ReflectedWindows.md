# Reflected windows for moving costs

**Status.** A hand estimate and [finite checks of the counting identity](verify_reflected_windows.py). It applies to either sign in the block transfer of [LayeredProfile, Section 3](LayeredProfile.md).

A run has $n\ge1$ consecutive blocks of equal length $1/b$. Let $X_j$ be the mean velocity on block $j=0,\ldots,n-1$. For the lower comparison assume that on any interval $I$ of consecutive blocks, if the moving costs are at most $A-\eta_2$ throughout those blocks, then
$$
                    \sum_{j\in I}X_j\ge |I|F(A)-C                  \tag{1}
$$
for every allowed $A$. Reversing the inequalities, using $A+\eta_2$ and $F_-(A)$, gives the upper version with $+C$ on the right.

Let $z(t)$ be $V$-Lipschitz on this run, taking values in the allowed interval of $A$. Assume the moving cost at each input is at most $z(t)-h-\eta_2$ at its own time $t$. If $m\ge0$ is integral and $(m+1)V/b\le h$, then
$$
       \boxed{\quad \frac1b\sum_{j=0}^{n-1}X_j\ge
            \int_{\rm run}F(z(t))\,dt
               -\frac Cb\,\frac{n+2m}{2m+1} .\quad}                 \tag{2}
$$
In the upper version use moving costs at least $z(t)+h+\eta_2$, replace $F$ by $F_-$ and reverse the inequality with a positive error. In particular a discontinuous velocity presents no problem.

## 1. Reflection and multiplicity

Extend the list of **indices** by reflection at both ends. More precisely for an integer $i$, let $u$ be its residue in $[0,2n)$ and set
$$
                     \pi(i)=\min(u,2n-1-u).
$$
For a time $t$ in block $j$, take the list $\pi(j-m),\ldots,\pi(j+m)$. Each input of the listed blocks is within $(m+1)/b$ of $t$, since $\pi(j)=j$ and $\pi$ changes by at most one in each step. Thus (1) may use the single number $A=z(t)$ for the entire list if we split it at the reflections. Each part is a consecutive interval in one orientation. Its sum uses the original comparison in chronological order, including when this part is read backwards.

Each step across an edge $kn-1,kn$ gives one split. Over all $n$ choices of center the total number of splits is $2m$, since for each offset $i=-m,\ldots,m-1$ exactly one $j$ in $[0,n)$ gives $n\mid j+i+1$. So there are exactly $n+2m$ parts. This counts singleton intervals correctly even at $n=1$.

Every block occurs $2m+1$ times in the union of the lists. Indeed $\pi(2n-1-i)=\pi(i)$, so symmetry of the offsets gives the same multiplicities over the other half of the $2n$ centers. Over the full period there are exactly two occurrences of any one index at each offset. Sum (1) on the parts, integrate on the central block, and divide the sum over all centers by $2m+1$. This proves (2). $\square$

## 2. Form used for the digital comparison

Use $m=\lfloor bh/V\rfloor-1$, $x=bh/V\ge1$. The error on a run of length $T=n/b$ is at most
$$
               \frac{C V}{2bh}\frac{2x}{2x-3}\,T+\frac Cb
                               \qquad(x>3/2).                      \tag{3}
$$
This follows from $2m+1\ge 2x-3$. The coefficient of $T$ before the integer correction is half the one from grouping with the worst cost in each group. The fixed loss remains at most $C/b$ per run.

For the lower rule of LayeredProfile use $z=z_+-I_+-1/b$ on an interval with its staircase terms and mismatch indicator fixed. The upper rule uses $z=z_-+I_-+1/b$. The transfer already reserves an angular tolerance $h$ at each input. Each subinterval in (1) can have a different starting rotation since the given order-two comparison is uniform in that rotation. No estimate for a reversed dynamics or a continuation across a spatial carry is required. Keep the original costs of omitted blocks and the mismatch gains.
