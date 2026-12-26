# Increasing clocks with repetitions and reverse bounds uniform in the stride

Let $b\ge2$, $D=b-1$, $s=s_b$ and $F(x)=x+s(x)$. We need the comparison bounds with the step of the clock itself varying with the size of the problem. Write $a_+=\max(0,a)$. All constants in this note depend at most on $b$. The proofs use the level argument in [OrderedDigits](OrderedDigits.md) and the coefficient induction in [AnyStride](AnyStride.md).

## 1. A repeated digit word

For $p\ge0$ let
$$
 A_p=D\left(3+\left\lceil\log_b(D(p+1)+1)\right\rceil\right).
$$
Read $0,1,\ldots,b^p-1$ in this order, repeating each symbol any finite **positive** number of times. From a nonnegative integer start, at each symbol $u$ perform
$$
 y'\ge F(y)+A_p-s(u). \tag{1}
$$
The path stays nonnegative and attains at least $b^p$ by the end (possibly already at the start). In fact it can be stopped at the first hit.

**Proof.** At $p=0$ the first step suffices and no decrease is possible. For $p\ge1$ write $B=b^{p-1}$ and let $Z=\max(0,Dp-A_p)$. A step loses at most $Z$. When $Z>0$ we have
$$
 Z+1+D\lceil\log_b(Z+1)\rceil\le D(p-1),\qquad Z<B .
$$
For $1\le j\le b$ and $1\le z\le Z$ complementation gives
$$
 F(jB-z)=jB-z+s(j-1)+D(p-1)-s(z-1)\ge jB+s(j).
$$
Thus after reaching $jB$ the path stays above or at $jB-Z$ for the rest of the word.

Split the word by its first digit $j=0,\ldots,b-1$. At entry to part $j$, level $jB$ has already been attained. If $(j+1)B$ has not yet been attained, set $x=(y-jB)_+$. For $j>0$ the strip bound and digit separation give
$$
 F(y)\ge jB+s(j)+F(x)
$$
until that next level is reached. Consequently $x'$ obeys (1) on the suffix word of depth $p-1$, since $s(jB+v)=s(j)+s(v)$ and $A_p\ge A_{p-1}$. For $j=0$ use $x=y$ without clipping, so nonnegativity follows from the smaller induction. In all cases the next level is attained by the end of this part. If it is attained early, the holding estimate ensures nonnegativity through the rest of the part. This proves the assertion by induction. $\square$

The same proof rules out a negative output on any prefix of the word. If a step chooses $w\ge y$ and instead uses $F(w)$ on its right side, apply the result to the sequence of **chosen inputs**, appending the actual last output. Each chosen input dominates the output of the preceding step, so this sequence satisfies (1). On a prefix ending at the first negative output this is impossible. On the full word some chosen input or the last output is at least $b^p$. This qualification suffices for the reverse bound.

In particular take a positive integer $q\le b^k$ and any residue $0\le r<q$. Use the clocks $t=r,r+q,\ldots$ below $b^{p+k}$. In the rule
$$
 y'\ge F(y)+Dk+A_p-s(t) \tag{2}
$$
nonnegativity holds and the path reaches $b^p$. Indeed $\lfloor t/b^k\rfloor$ reads exactly a repeated word and $s(t)\le s(\lfloor t/b^k\rfloor)+Dk$. This bound depends on the digit length of $q$, even when $q$ is much larger than $p$.

## 2. Reverse clocks

For $H\ge1$ and integer $a$, let $R_{a,q}(H)$ be the supremum of states in
$$
 X'=\max(H,G(X)+a-s(t)),\qquad G(X)=\max_{0\le x\le X}F(x),\qquad X_{\rm start}=H,
$$
on any finite decreasing progression of nonnegative clocks with step $-q$. Then
$$
 \boxed{\quad\log_b(1+R_{a,q}(H))
 \ll_b (1+a_++\log_b(1+H))\,(1+a_++\log_b(1+H)+\log_b q).\quad} \tag{3}
$$

It suffices to treat whole lists of a single residue below powers of $b$, since the floor permits starting earlier and the update is nondecreasing in the bound. Set $k=\lceil\log_b q\rceil$. Suppose $R_{a-1,q}(H)<b^\ell$ with $\ell\ge1$. Put
$$
 n=\ell+k+\lceil(a_++A_\ell)/D\rceil.
$$
On a whole list below $b^j$ with $j\ge n$, start at $X=b^\ell-1$. Until hitting the floor let $y=b^\ell-1-X$. For a maximizer $x\le X$ put $w=b^\ell-1-x$. While $X<b^\ell$ and the output is above the floor, we have
$$
 y'=F(w)+D(j-\ell)-a-s(u),\qquad u=b^j-1-t .
$$
Here $w\ge y$ and $u$ increases by $q$ from a residue below $q$. On $u<b^{\ell+k}$, (2) applied to the chosen inputs ensures that $X$ cannot reach $b^\ell$ and that the floor must be hit. Indeed neither $w$ nor a final $y'$ can be at least $b^\ell$ while all states are nonnegative. At the hit there is agreement with the list started at $H$, since the update is monotone. This argument applies also when the starting ceiling is the floor.

On lists of depth at most $n$ the peak from $H$ is strictly less than $b^v$ with
$$
 v=n+\lceil\log_b(n+2)\rceil+C_b
$$
for a sufficiently large constant $C_b$. Up to a first failure the bound $H+(Dv+a_+)b^n<b^v$ applies. For a list of depth $j+1$ with $j\ge n$, split by the leading digit. Each positive-prefix part has coefficient at most $a-1$ on the low clock. Starting below $b^\ell$, it stays there by comparison with the ceiling-started list at coefficient $a$ up to agreement and the floor-started bound at coefficient $a-1$ thereafter. The zero-prefix part also agrees with the floor-started list and uses the depth-$j$ induction after agreement. Thus $R_{a,q}(H)<b^v$ (the states are integers).

Start with $\ell_0=\lceil\log_b(H+1)\rceil$ and coefficient $-D\ell_0$, where the floor is invariant. Write $B_0=1+\ell_0+a_+$. There are at most $O_b(B_0)$ increases of the coefficient and each increases the exponent by at most
$$
 O_b\big(B_0+k+\log_b(\ell+k+2)\big).
$$
After $j$ increases the exponent is at most $\ell_0+Cj(B_0+k)$ for a sufficiently large $C=C(b)$, by induction using $j=O_b(B_0)$ and $\log_b(2+C)=o(C)$. This proves (3).

## 3. Allowing one skipped unit

Suppose on a finite piece of decreasing clocks the step is $-q$ except possibly once when it is $-q-1$. Replace that step by $-q$ without changing the first clock. The modified clocks $u$ satisfy $s(u)\le s(t)+1$ since they equal $t$ or $t+1$. Thus the peak from $H$ is bounded by $R_{a+1,q}(H)$. This observation lets (3) apply to the leading digits of products with multiplier $q b^t+W$ on intervals short enough for at most one extra carry.
