# Prescribing a word of meeting classes on one phase

Let $b$ be sufficiently large, $D=b-1=2^\alpha m$ with $m$ odd, and $T_e(x)=x+s_b(x)+e$ with a fixed $e\ge0$. We use one nonzero label $\mathcal R$ of $x+e\bmod m$, of length $\ell$. Fix **one** phase $\phi\in\mathcal R$ and a congruence $x\equiv a\bmod D$ with $a+e\equiv\phi\bmod m$. A meeting class is defined using arbitrary future times, allowing unequal numbers of iterations.

**Theorem (hand argument).** For every $t\ge1$ there is a positive multiple $g_t$ of $D$ with
$$
                       g_t\ll_{b,e} t\log(2+t)                     \tag{1}
$$
such that **every word of length $t$ in the meeting classes of this label** occurs on a progression
$$
               x,x+g_t,\ldots,x+(t-1)g_t,\qquad x\equiv a\bmod D.
                                                                    \tag{2}
$$
The common difference can be chosen before specifying the word. Occurrences exist arbitrarily far out. The theorem is vacuous as a source of variation if the label has one class.

More precisely, choose at most $\ell$ targets on the label below or at $M$. At each of the $t$ sites prescribe one of these targets. For all sufficiently large $M$ in terms of $t,b,e$, one can place (2) strictly after $M$, with each site meeting its prescribed target by $M+O_{b,e,t}(M/(\log_b\log_b M)^c)$ for some $c>0$. To pass from this assertion to the word statement use one fixed target per class, since the total is at most $\ell$ by [PeriodBound](PeriodBound.md).

## 1. Separating the sites

Use the ordinary case of [LocalTargets](LocalTargets.md), with its notation $\delta,d,N,W,X$ and its representatives of the label at the inner drift $d$. Use $r\le\ell$ named target slots. Prepare all assignments of representative phases to the $r$ slots, at most $\ell^\ell$ assignments. Thus the number of copies of the word is bounded independently of its length. In each copy choose the row corrections $1\le k\le\ell$ at the individual sites so that $2^{N-k}\phi$ gives the representative phase assigned to its target slot. We now justify why the individual choices can be made even for the same input phase.

Choose $N=b^{q+1}-1$ so there are at least $\ell^\ell t$ disjoint free pairs of consecutive indices above $b^q+1$ in Section 3 of LocalTargets. One can take $N=O_b(t)$: at least a fixed fraction of the indices in this interval can be used in such pairs by grouping $b$ consecutive indices at a time. Take $g_t$ the smallest multiple of $D$ above $C_1 t\log(2+t)$ with $C_1$ sufficiently large in terms of $b,e$. For every copy prescribe $t$ separate values of $R$, in decreasing order spaced by $g_t$. Use successive blocks from the same progression for the different copies. Its least element is in $[g_t,g_t+D)$ and all elements have residue $d-e-a\bmod D$. Each site is the single input $X-NW-R$. Thus within each copy the actual sites increase by $g_t$.

Run (5) of LocalTargets with $r_N=R-1$. At every ordinary step with zero translation, and at the end of every assignment pair on a still unassigned item, the residual of such an item changes by at most
$$
                   C_b(1+\log(2+\ell^\ell t g_t)) .                \tag{3}
$$
For the pair, apply (7) there. If the tested value is $x=F(r_j)+\delta$ and the selected minimum is $a_*$, the next value after both steps is
$$
            x+s_b(x-a_*-1)+2\gamma-1+\delta
                               +D\lfloor a_*/D\rfloor-a_* .
$$
The last three terms and the term involving $\gamma$ together are bounded in terms of $b$. The argument of the digit sum is at most $x$. The bound (3) uses residuals at most twice their original maximum. This assumption verifies itself by induction: the total of (3) through $N=O_b(t)$ steps is below $g_t/4$ by increasing $C_1$. The same bound with one further step includes the test $F(r_j)+\delta$. Hence two different unassigned sites never tie, even within the same copy. Assigned values dominate the unassigned tests once $d$ is large for this fixed $t$.

Each reserved pair can therefore select a single site with its own correction. All positive-index inputs stay nonnegative, as in LocalTargets. The fixed lower translations and the choices of $W,X$ there are unchanged. First follow the target points through $X$ and assign their bounded representatives to the slots. The prepared copy with those assignments now gives (2) and the stated meeting deadline. The constants in the translation lemma and the minimum threshold on $M$ can depend on $t$. None enter the estimate of $g_t$. $\square$

## 2. A restriction on the words of an invariant

Let $c$ be a finite-valued function on this label satisfying $c(T_e(x))=c(x)$. It need not distinguish every pair of classes. Consider the sequence
$$
                c(a_0),\ c(a_0+D),\ c(a_0+2D),\ \ldots ,
$$
starting at any nonnegative $a_0$ in the prescribed progression. Let $p(L)$ count its different consecutive words of length $L$. If $c$ has at least two values on the label, then on **every** one of these progressions
$$
              \boxed{\qquad
        \log p(L)\gg_{b,e}\sqrt{L/\log(2+L)},\qquad
                            \log p(L)=o_{b,e,c}(L).
                  \qquad}                                          \tag{4}
$$
For the lower bound choose two classes with different values. The same positions within the word of length $1+(t-1)g_t/D$ distinguish all $2^t$ binary choices. Extend each word to the right if necessary and use (1). This gives the bound for all sufficiently large $L$.

For the upper bound use [LocalDigits, (1)](LocalDigits.md) at fixed gap $D$ and constant drift. Uniformly in a long interval of consecutive integers, all but a vanishing fraction of inputs meet the start $D$ later at the same clock. Restricting to one residue costs a factor at most $D+o(1)$ at the fixed base. Thus every word of length $L$ has $o(L)$ changes of value, uniformly. For a fixed alphabet of size $q$, words with at most $r$ changes number at most $q\sum_{i=0}^r\binom{L-1}i q^i$. At $r=o(L)$ this has logarithm $o(L)$. This proves (4).

In particular, an upper bound $o(\sqrt{L/\log L})$ on the **logarithm** of this word count for a separating invariant would be impossible. The two bounds in (4) are consistent and do not decide whether the separating invariant exists.

The [integer checks](verify_local_targets.py) include separate assignments to equally spaced sites of the same residue and the accumulation of errors in (3).
