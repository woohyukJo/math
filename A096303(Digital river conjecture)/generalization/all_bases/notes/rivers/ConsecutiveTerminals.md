# Consecutive last vertices of a truncated river

Use the terminal set $\mathcal B(N)$ from [CutoffMaximum](CutoffMaximum.md) for $F(x)=x+s_b(x)$, $D=b-1$. Write $C(N)$ for the longest interval of consecutive integers contained in $\mathcal B(N)$, and $T(N)$ for the length of its terminal run ending at $N$. Set both lengths to zero for $N=0$ and $N=-1$. Write $G(k)=\max_{0\le x\le k}F(x)$.

**Theorem.** For integers $0\le j\le k$ let $A(k,j)$ be the greatest $N\ge0$ with $C(N)\le k$ and $T(N)\le j$. Then
$$
 \boxed{\quad
 A(k,0)=0,\qquad
 A(k,j)=A(k,j-1)+1+
          b^{\left\lfloor(A(k,j-1)+G(k)+2)/D\right\rfloor}
                        \quad(1\le j\le k).
        \quad}                                                     \tag{1}
$$
In particular the last $N$ with $C(N)\le k$ is $A(k,k)$. The longest interval tends to infinity in every base. The precise size of its lower envelope, with $t=\log_b^* X$, is
$$
                     \min_{N\ge X} C(N)=t-\log_b^*t+O_b(1)
                          \qquad(X\to\infty).                       \tag{2}
$$
There is no analogous divergence for the suffix alone. For example $T(b^a+1)=1$ at all $a\ge1$, since $F(b^a)=b^a+1$.

## 1. A test for an entire interval

For $y\in\mathbb Z$ put $I_y=\{v\ge0:F(v)<y\}$. This set contains $k+1$ consecutive integers exactly when $y>G(k)$. Indeed the forward implication uses
$$
                         \max_{a\le v\le a+k}F(v)\ge G(k)
$$
for every $a\ge0$. If $v_*\in[0,k]$ realizes $G(k)$, then $a\le v_*$ already includes this point. Otherwise $F(a+k)\ge a+k>2v_*\ge F(v_*)$. Conversely the first $k+1$ integers suffice.

## 2. The last cutoff

Use $N=B+r$ with $B=b^a$ as in (5) of CutoffMaximum. Its last set is a reflection of $I_y$ with $y=Da-1-r$. Thus $C(N)\le k$ requires
$$
                             Da\le r+1+G(k).                          \tag{3}
$$
When $r\ge1$, the point $B$ does not leave the interval since $F(B)=B+1\le N$. It separates the reflected set from all later last vertices. The other two terms of (5) have longest run at most $k$ precisely when $C(r-1)\le k$ and $1+T(r-1)\le k$. In fact the suffix length at $N$ is exactly $1+T(r-1)$.

Use induction on $j$ in (1). A positive cutoff always contributes its last point. For $j\ge1$, the preceding paragraph gives $r\le A(k,j-1)+1$ when $r\ge1$. The inequality holds also at $r=0$, and (3) always applies. These are the required upper bounds on both terms of $N$. For equality take $r=A(k,j-1)+1$ and the indicated exponent. We have $r<D(a+1)\le Db^a$, so this is a valid leading power. The reflected set contains no $k+1$ consecutive integers by (3). The separating point and the induction hypothesis now give $T(N)=j$ and $C(N)\le k$, proving (1).

For drift $e\ge0$ and $N\ge e$, append the interval $(N-e,N]$ to the zero-drift terminal set at $N-e$. The longest length is $\max(C(N-e),e+T(N-e))$. Thus for $k\ge e$ the largest cutoff with longest length at most $k$ is $e+A(k,k-e)$.

## 3. Tower height

Use the towers $B_0=1$, $B_{n+1}=b^{B_n}$. Uniformly for $1\le j\le k$,
$$
                   \log_b^* A(k,j)=j+\log_b^*k+O_b(1).             \tag{4}
$$
For the upper bound put $R=G(k)+2\le2k+2$. If $A(k,j)+R\le x/2$ with $x$ sufficiently large, then $A(k,j+1)+R\le x/2+1+b^{x/2}\le b^x/2$. Start at $j=0$ with $x=B_{\log_b^* k+c_b}$ for a suitably large fixed $c_b$.

For the lower bound choose a fixed integer $c$ so $b^{c-1}\ge D(1+c)$. If $A(k,j)+R\ge D(B_l+c)$ then $A(k,j+1)+R\ge D(B_{l+1}+c)$. Since $R\ge k$, for all large $k$ one can start at $l=\log_b^*k-2$. For the final comparison one may drop $R$, since already $A(k,1)\ge R$ eventually. This proves (4).

Let $k$ be the smallest integer with $A(k,k)\ge X$. The upper bound in (4) at $k$ and the lower bound at $k-1$ give $t=k+\log_b^*k+O_b(1)$. In particular $k\sim t$, so the two iterated logarithms of $k$ and $t$ differ by at most a bounded amount. This proves (2). $\square$

The [checks](verify_cutoff_maximum.py) cover the two separate run lengths together with the full component count.
