# Projecting a fast hit to a short mesh at every base from 128

**Status.** Proof with the finite and uniform certificates in [CellCeiling](CellCeiling.md). The two height ranges overlap. The large split point is used only in inequalities.

Let $b\ge128$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. Write
$$
 0\le a\le\lfloor b/2\rfloor+1,\quad
 q=\lfloor b/2\rfloor+2+\lceil3b/8\rceil,\quad H_h=3b(h+2)^{13}.
$$
Consider nonnegative portions of $x'=F(x)+a-s(t)$ or its upper inequality, of arbitrary entry clock. For $h\ge23$ use $S=b^h$, $P=bS$.

**Theorem.** On $[0,S]$ from any height at most $H_h$, there is no hit of $P$ by $qS/b$. The peak is less than $2P$, and if present at the deadline,
$$
                          x(S)\le P+D(h+1)+a.                       \tag{1}
$$
The statement does not require a phase condition. Section 3 projects a hit preserving a prescribed deadline phase, including a hit on the very last clock.

## 1. A moving spatial bound

For $h\ge b^{b^{11}}$ the early exclusion is [DeepPassage](DeepPassage.md). Suppose $23\le h<b^{b^{11}}$. Take the order $k$ and fraction $r$ of CellCeiling, put $T=b^k$, $B=bT$ and $p=\lceil\log_b H_h\rceil$. Thus $p\le 14 b^{11}$. Use the integer
$$
 K=\begin{cases}
          b^p+1 &\text{if }p\le b^2,\\
          b^p+b^{12}+1 &\text{otherwise}.
    \end{cases}                                                    \tag{2}
$$
The two jobs of the extra digits are different. The last one controls a crossing from immediately below the pivot. At very high orders an input an entire $B$-cell farther down can still gain more than $B$ in a single step. The digit at place 12 keeps the long string of maximal digits far enough below the pivot even then.

Until a first hit of $P$, test the moving pivots $(j+K)B$ on clock cells $[jT,(j+1)T]$. On any nonnegative excess the coefficient is at most
$$
                       a+s(j+K)-s(j)\le a+3.
$$
This is at most the allowed coefficient in CellCeiling. A crossing of the pivot from below enters at height at most $rB$. Indeed an input below $jB$ cannot cross since $KB>H_h$ and all upward jumps below $P$ are at most $H_h$. Otherwise write the input as $(j+u)B+w$ with $0\le u<K$, $0\le w<B$. By subadditivity and the clock prefix the new excess is at most
$$
              -(K-1-u)B-1+D(k+1)+a+s(u).                            \tag{3}
$$
For $p\le b^2$ use $s(u)\le Db^2$. For $p>b^2$ and $u\ge b^p$ use $s(u)\le 1+12D$. Both bounds fit $B/40$ since $3\le k\le5$. For $u<b^p$ in the last case use $s(u)\le Dp\le14 b^{12}$ and $K-1-u\ge b^{12}$. This proves the crossing assertion.

The original entry is below the pivot. The cell estimate gives peak at most $(j+K+1+r)B$, hence an excess at the next cut of at most $rB$ if present. This proves the induction, including a partial final cell. We conclude that
$$
                 x(t)\le bt+(K+2)B\le bt+2b^7 H_h < bt+P/20 .
$$
For the last inequality use $120(h+2)^{13}<b^{h-7}$, first at $b=128$, $h=23$ and then by increments. Since $q/b\le0.90$, this excludes the proposed early hit.

## 2. The end of a cell

After the first hit of $P$ remove $P$ in position and $qS/b$ in time on every nonnegative excess. The upper coefficient is at most $a+1-q\le-\lceil3b/8\rceil$. Every fresh crossing has height at most $H'=D(h+1)+a$. Thus [UpperDigit, (1)](UpperDigit.md) gives an upper bound for the excess
$$
                   V=b^v,\qquad v=1+\max(10,\lceil\log_b(2H')\rceil).
$$
We have $2v+1\le h$ since $2b(h+2)\le b^{\lfloor(h-3)/2\rfloor}$ from $h=23$ onwards. This proves the peak assertion. During the last $V$ inputs on the **original** clock the cost is at least $D(h-v)$, while a state between $P$ and $P+V$ has digit sum at most $1+Dv$. Thus a continuing excess decreases by at least one per step. A fresh crossing still starts at most at $H'$, proving (1).

## 3. The projected witness

Put $D=2^\alpha m$, $m$ odd, and let $\sigma$ be doubling on a nonzero stable cycle modulo $D$ of period $\ell$. Write $\ell=Gu$ with $G$ dividing a power of $b$ and $(u,b)=1$. Take a minimal orbit $\mathcal P$ of $\sigma^G$. Fix
$$
        n=\max(24,1+\lceil\log_2 b\rceil),\qquad
        B=b^n,\quad T=B/b .
$$
Then $G\mid T$ since $G<b$, and $\sigma^T$ acts transitively on $\mathcal P$. Assume that at coefficient $a$ the exact comparison with
$$
                x(t)-t+a-1\equiv 2^t p_0\pmod D,\qquad p_0\in\mathcal P
$$
has a hit of $bS$ by $S$ for arbitrarily high orders from entries of height at most $h^{12}$. Take a deadline tag $\pi=\sigma^S p_0$ occurring for arbitrarily high such hits. Then for **every** $p\in\mathcal P$ there is a witness $U$ with that normalized parameter, with
$$
 \begin{gathered}
  1\le l\le u,\qquad 0\le i_0\le lT,\qquad
                      0\le U(i_0)\le Dn+a,\\
   U(i+1)=F(U(i))+a-s(i),\qquad
               U\text{ attains }lB\text{ by clock }lT.                \tag{4}
 \end{gathered}
$$

For the projection take the last $l$ children of the parent at order $h$, each of clock length $S/b$ and spatial width $S$. We first apply this with $l=1$. At the start of child $j$ use pivot $jS$. On its nonnegative excess the upper coefficient is at most $a$ since the prefixes match. Any new crossing from below has excess at most $Dh+a$, by the digit bound below $jS$ and clock cost at least $j$. The inherited allowance after the first child is also $Dh+a$ by (1). The original floor fits $H_{h-1}$ in the first child. At any later parent obtained by projection from order $h+1$, the floor $D(h+1)+a$ also fits $H_{h-1}$. Thus the peak in child $j$ is strictly below $(j+2)S$, excluding attainment of the full target before the final child.

On the last nonnegative portion above $(b-1)S$ leading to the hit, both prefixes now add **exactly**, as all inputs precede the target. This projects the hit to order $h-1$, with entry at most $Dh+a$ and the same deadline tag. Subtracting both prefixes rotates the normalized parameter by the removed clock, which preserves the orbit throughout. Continue down to the parent of clock length $bT$ and position target $bB$, i.e. order $n$.

At that parent choose $1\le l\le u$ with $\sigma^{lT}p=\pi$. We have $u<b/2$ by [WideFast, Section 2](WideFast.md). Start the last portion at or after the cut $(b-l)T$ above the positive pivot $(b-l)B$. The same bounds at this cut and the same first-crossing calculation give (4). Until the first attainment both removed prefixes add exactly, also for this longer portion. This proves the witness assertion. $\square$

See [MeshTracking](MeshTracking.md) for the application to a lower comparison one unit higher and [the integer checks](verify_mesh_passage.py) for the two sparse digits, projection constants and congruences.
