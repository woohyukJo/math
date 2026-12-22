# Prescribing digit sums of successive multiples

Fix a radix $b\ge2$. Put $D=b-1$, $s=s_b$ and
$$
 i^\circ=i/b^{\nu_b(i)},\qquad
 \nu_b(i)=\max\{v:b^v\mid i\}\quad(i\ge1).
$$
The identity $s(iZ)=s(i^\circ Z)$ holds even when $b$ has several prime factors. We show that all remaining coordinates can be adjusted successively, in steps of $D$. This supplies the common integer used in [ChosenDrift](ChosenDrift.md).

## 1. A pair of digit strings

**Lemma.** For $1\le j\le n$ with $b\nmid j$, there are two strings representing integers $W_j^+,W_j^-$, each of the same length $O_b(\log(2n))$, with the following property. Multiplication by any $1\le i\le n$ fits in that length and
$$
 s(iW_j^+)-s(iW_j^-)
  =D\,{\bf1}_{\,i^\circ=jw\text{ for some }w\ge1,\ (w,b)=1}. \tag{1}
$$
In particular, all earlier differences are zero and the difference at $j$ is $D$. Leading zeros are permitted.

**Proof.** Factor $b=\prod_{p\in\mathcal P}p^{a_p}$ and write
$$
 j=k t,\qquad (k,b)=1,\qquad t=\prod_{p\in\mathcal P}p^{e_p}.
$$
Choose the least power $N$ of $b$ exceeding $n^2$ and put $u=\lfloor(N-1)/k\rfloor$. For an integer $L\ge0$ consider the difference
$$
 \Delta_i(L)=s(i(u+1+LN))-s(i(u+LN)).
$$
Its contribution below $N$ is independent of $L$. If $k\nmid i$, the two products have equal quotients on division by $N$: their unshifted values are within $i$ of $iN/k$, whose distance to the nearest multiple of $N$ is at least $N/k>i$. Thus $\Delta_i(L)$ is constant in $L$.

For $i=kd$, the unshifted quotients are $d-1,d$. The upper digits contribute the change from $d(1+kL)-1$ to $d(1+kL)$, so
$$
 \Delta_i(L)=c_i+1-D\nu_b(d(1+kL)), \tag{2}
$$
where $c_i$ is independent of $L$. We used the digit sum change under adding one, counting trailing digits equal to $D$.

Choose $K=2+\max_{p\in\mathcal P}\lfloor e_p/a_p\rfloor$. For each subset $A\subseteq\mathcal P$, choose $0\le L_A<b^{K+1}$ with
$$
 v_p(1+kL_A)=K a_p-e_p-{\bf1}_{p\in A}\qquad(p\in\mathcal P).
$$
Indeed, for required valuation $f_p\ge0$ impose $1+kL_A\equiv p^{f_p}\bmod p^{f_p+1}$. The Chinese remainder theorem applies as $k$ is a unit at every such prime and $\prod p^{f_p+1}\le b^{K+1}$.

The alternating sum in (2) can now be evaluated exactly. Since
$\nu_b(z)=\sum_{r\ge1}\prod_{p\in\mathcal P}{\bf1}_{v_p(z)\ge r a_p}$, we have
$$
 \sum_{A\subseteq\mathcal P}(-1)^{|A|}\nu_b(d(1+kL_A))
 =\sum_{r\ge1}\ \prod_{p\in\mathcal P}
     {\bf1}_{v_p(d)=e_p+(r-K)a_p}. \tag{3}
$$
At each prime this is just the difference of the two adjacent threshold indicators. Some $e_p<a_p$ since $b\nmid j$, so $r<K$ is impossible. There is at most one contributing $r$, and it occurs precisely when $d=t b^{r-K}w$ with $(w,b)=1$. Together with $i=kd$ this is the condition in (1).

Choose a power $C$ of $b$ just above $nN(b^{K+1}+2)$. In one slot of width $\log_b C$ for each $A$, put $u+L_A N+1$ in the plus string and $u+L_A N$ in the minus string when $|A|$ is odd. Reverse these choices when $|A|$ is even. Each slot product is less than $C$, so the slots add their digit sums independently. The difference between strings is $-\sum_A(-1)^{|A|}\Delta_i(L_A)$. The constant terms cancel and (3) proves (1). The length bound follows from $K=O_b(\log(2n))$ and the fixed number of slots. $\square$

For example, when $b=6$ the coordinate $j=4$ can be varied without varying any of $1,2,3$. The condition $6\nmid4$ suffices even though $4$ is not a unit modulo $6$. The same change is forced at $24$ if that coordinate is included.

## 2. Successive choices inside a single integer

Take $L$ copies of the pair for each $j\le n$ with $b\nmid j$ and concatenate one choice in each copy. A fixed leading part may be added above all the slots. Write $Z_0$ for the result using all minus choices. Changing $l_j$ of the $L$ copies for coordinate $j$ gives
$$
 s(iZ)=s(iZ_0)+D
 \sum_{\substack{j\mid i^\circ\\(i^\circ/j,b)=1}} l_j ,
 \qquad 0\le l_j\le L . \tag{4}
$$
There is no carry across slot boundaries, including the boundary with the leading part. The adjustable part occupies $O_b(nL\log(2n))$ places, and $Z\equiv Z_0\bmod D$ throughout by (4) at $i=1$.

Thus when $b\nmid i$ and the choices for earlier coordinates are fixed, $s(iZ)$ ranges over a known progression of length $L+1$ and step $D$. Every later choice preserves all those earlier sums. At $b\mid i$ the value is already determined by $i^\circ$. For the application only the length and spacing of the progressions matter. The additive constants in them may depend on all earlier choices.
