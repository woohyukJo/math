# A finite-height bound and short exact witnesses

Use $b$ sufficiently large, $D=b-1$, $F(x)=x+s_b(x)$, $s=s_b$ and a stable nonzero cycle $\mathcal P$ modulo $D$. In the notation of [RaisedCoefficient](../rivers/RaisedCoefficient.md) and [SpeedEnvelope](SpeedEnvelope.md), write
$$
 c_-=1-\lceil b(\Lambda+\eta_b)\rceil,\qquad
 C=1-\lfloor b(\Lambda-\eta_b)\rfloor,\qquad
 L=\log b,\qquad V=C-c_-+6 .
$$
Thus $c_-<a_0\le C$, $V\le 2b\eta_b+8$ and $|a|\le b/5$ for $c_-\le a\le C$. Here $a_0$ is the ordered upper threshold on the full cycle. Use unit clock, upper or exact rule, and the specified doubling order on the input phases $x-i+a-1\bmod D$ at coefficient $a$.

**Finite-height assertion.** For every integer $n\ge L^{35}$, $S=b^n$, $c_-<a\le C$, on clocks in $[0,S]$ an entry of height at most
$$
                              H_n=b^4 n^{12}
$$
cannot attain $S/2$ by clock $VS/b$. The peak through clock $S$ is at most $S+S^{1/4}$. At clock $S$ itself the height, if present, is at most $S+2b$.

The point is the range of $n$. A statement only for sufficiently large $n$ after $b$ was fixed would not justify the choice of mesh in [TwoUnitTransfer](TwoUnitTransfer.md).

## 1. Quantitative descent of the speed bound

We detail the uniformity in height. Put
$$
 \xi=U+a/b,\quad \xi_-=U+c_-/b,\quad
 \omega=1-\xi_-,\quad
 \lambda_0=(L-150\log L)/\omega .
$$
Here $U$ is from SpeedEnvelope and $\omega\gg L^{-2}$ by its Section 2, because $c_-<a_0$. Retain $m_0=\lceil L^{60}\rceil$, $T=\lceil b/m_0\rceil$, $w=T/b$, $\rho=L^{-4}$ and the function
$$
                         f(x)=e^{x-1-\lambda_0(1-x)_+-(1-x)_+^2}.
$$
For $|a|\le2b$ let $g_i(\xi)$ be the maximum height divided by $Tb^{i+1}$ from the floor $H_i$ on $[0,Tb^i]$. Full rotations are allowed. We prove
$$
              g_i(\xi)\le2 f(\xi)\quad(\xi\ge\xi_-,\ i\ge L^{32}),\qquad
              g_i(\xi)\le b^{-10}\quad(\xi\le\xi_-,\ i\ge L^{32}). \tag{1}
$$

For $i\ge L^{30}$ the bound below or at $\xi_-$ holds already. Apply the arbitrary-floor bound of [FasterMargin](FasterMargin.md) with
$$
                     p_i=\max(h_0,\lceil\log_b H_i\rceil),
$$
where $h_0=O(1+L^{1/3})$ is its prescribed height. The peak is less than $b^{3p_i}$ and $3p_i<i/10$ for all such $i$. The estimate is uniform up to arbitrarily large $i$ by the logarithmic dependence of $p_i$ on $i$.

The first estimate of SpeedEnvelope at finite height is
$$
                 g_i(\xi)\le e^{\xi-1}+O(L^{-60})\qquad(i\ge L^{30}).
$$
Indeed the initial weight in the proof there is at most $1+H_i$, which is at most $b^{-10}$ times $(\sum_{d=0}^D e^{-d/b})^i$ uniformly in this range. The remainder term in GroupSpeed, Section 4, is bounded by a constant times $b^{3/4}$ times $1+(\sum_{d=0}^D e^{-d/b})^{i-1}$. All other bounds there are independent of $i$. Counting whole height units, as in SpeedEnvelope, gives the estimate. In particular $g_i\le10$.

Let $M_i=\max_{\xi\ge\xi_-} g_i(\xi)/f(\xi)$ over the indicated finite coefficient range. It is $O(b)$ since $f(\xi_-)\gg L^{150}/b$. We claim for $i\ge L^{30}+1$ that for an absolute constant $\gamma>0$,
$$
                M_i>2\quad\Longrightarrow\quad
                M_{i-1}>(1+\gamma\rho^6)M_i . \tag{2}
$$
Use the maximizing coefficient at height $i$ and a maximizing path. Put $G=g_i(\xi)$. As in SpeedEnvelope, (5), $\xi<1$, $1-\xi\ge10\rho$ and $G\gg L^{150}/b$. If (2) fails, then on each shorter interval of Section 3 there the bound (4) is now
$$
           \Delta y\le\Delta t\,g_{i-1}(\xi')+O(1/b).
$$
There is no limit error. The crossing into the next pivot has height $O(b(i+3))<H_{i-1}$ because all positions are below $20Tb^{i+1}$. The coefficient range and the clock translations are unchanged. Terms with $\xi'<\xi_-$ use $g_{i-1}\le b^{-10}$ and can be absorbed into the additive error.

Everywhere else $g_{i-1}(\xi')\le(1+\gamma\rho^6)M_i f(\xi')$. Thus (7) of SpeedEnvelope holds with the additional factor $1+\gamma\rho^6$ multiplying its first term. Both inequalities in (8) there use only the first estimate above, so the definite loss of Section 5 still holds with the same absolute constant. The initial height in normalized units is less than $b^{-10}$, so the weighted integral of the actual increase differs from the one used there by at most this further error. Consequently, writing $A_\lambda=\int_0^1 e^{-\lambda t}dt$ as there,
$$
       A_\lambda G\le A_\lambda G-c_*G\rho^6
                  +O(\gamma G\rho^6+GL^3 w+1/T)
$$
with the same positive absolute $c_*$, uniformly for $0<\gamma\le1$. Choosing $\gamma$ small proves (2). If $M_i>2$ at $i\ge L^{32}$, iteration down to $\lceil L^{30}\rceil$ gives a ratio exceeding $\exp(\Omega(L^8))$, contradicting $O(b)$. This proves (1).

## 2. A cell and its last clocks

Apply the short interval argument of SpeedEnvelope, Section 6 at spatial scale $S=b^n$ and clock unit $S/b$. Until the level $\sigma\omega S$ with
$$
                    \sigma=\tfrac1{1000}(\log L/L)^{1/3},
$$
each shorter interval uses a parameter at most $\xi_-+2\sigma\omega$ after both prefix removals. Here $(C-c_-)/b=o(\sigma\omega)$, and the initial height is negligible. This application uses (1) at $i=n-2$, so there is no asymptotic assumption on $n$ beyond the one stated. Per clock unit the increase divided by $S$ is at most $b^{-1+4\sigma}$. Since $V\le b^{1-6\sigma}$, this rules out the level, and in particular $S/2$, through clock $VS/b$.

On the remaining clocks subtract $VS/b$ from time and $S$ from the state whenever the latter is at least $S$. The coefficient on the excess is at most $a+1-V\le c_-$ with the correct phase. The clock prefix adds exactly throughout the remaining interval. Each crossing has height at most $Dn+|a|+1$. Thus every excess has peak at most $b^{3p_n}$ by FasterMargin. This proves the peak assertion.

In the final $b^{3p_n+1}$ input clocks the costs are at least $D(n-3p_n-1)$ by complementation. Above $S$ the state digit sum is at most $1+D(3p_n+1)$. Hence an inherited excess ends in this interval. A fresh crossing into the excess on the same interval has height at most $D(3p_n+1)+|a|$ and cannot remain above $S$ for another step. At the final output the only possible nonnegative excess therefore comes directly from below $S$, giving at most $a-1$ by $s(S-1)=Dn$. This proves the finite-height assertion.

## 3. Extracting a witness of prescribed incoming phase

Let $\mathcal P'$ be one minimal rotation orbit as in [FirstUnitCoefficient](FirstUnitCoefficient.md), and $c$ its first exact unit-speed coefficient. Suppose that some record at $c$ on this orbit is an **early hit**. Fix
$$
                     k\ge 2L^{35},\qquad S=b^k .
$$
For each $p\in\mathcal P'$ there is an integer $1\le t\le|\mathcal P'|$ and an exact comparison $U$ at $c$ with normalized phase $p$, starting with
$$
         0\le i_0<V S/b,\qquad 0\le U(i_0)\le D(k+1)+2b ,
                   \qquad U(i)-i+c-1\equiv2^i p\pmod D, \tag{3}
$$
and attaining $tS$ by clock $tS$, without a preceding negative output. The actual cutoff in this assertion depends only on the finite-height estimates. We do not need the list to have stabilized at $k$.

Indeed choose the tag $\xi$ of an early record. Multiplication by $2^S$ permutes the minimal orbit transitively, since $k$ exceeds the stabilization exponent for the cyclic group (at most $\log_2 b$). Choose $1\le t\le|\mathcal P'|\le b-2$ with $2^{tS}p=\xi$. Start with an arbitrarily high witness for this hit from the polynomial floor of FirstUnitCoefficient. The following descent keeps its pair and its tag.

At any level $n\ge k$ with mesh $M=b^n$, take such a witness at height $n+1$ with entry bounded by $H_{n+1}$. In the first cell of length $M$ the finite-height argument still applies because the initial height $(n+1)^{12}b^4$ is $o(\sigma\omega M)$ uniformly, and subsequent crossings fit the same small floors. On each successive cell apply the argument to the nonnegative excess after equal prefix removal. A fresh crossing from below has height at most $D(n+1)+2b$, and the excess inherited at the left endpoint is at most $2b$ by Section 2. This proves that the level $bM$ is first reached in the last cell. Its last nonnegative portion over $(b-1)M$ gives a witness at height $n$ with unchanged pair and tag. If it started earlier than the cell use the state at its left clock. These translations preserve the allowed phases.

Continue down to height $k+1$. On the last $t$ cells take the last nonnegative portion above $(b-t)S$ up to the hit, restricting it to clocks starting at $(b-t)S$ or later. Subtract this pivot from both coordinates. Every input up to the hit fits the $t$ whole cells since $b-t$ is a single digit. The resulting exact path has the stated phase and initial height by the same argument.

If its initial clock were at least $VS/b$, on the remaining part of the first cell remove that clock prefix alone, obtaining subcritical coefficient $c-V$. The peak there would be below $S/2$ by FasterMargin. From the second cell onward use time pivot $jS$ and position pivot $(j-1)S$ on cell $j=1,\ldots,t-1$. The new upper coefficient is $c-1$, and the first height on the second cell is at most $b^{3p_k}$. Section 2 allows this larger first height directly since $b^{3p_k}=o(\sigma\omega S)$ and all fresh crossing sizes are unchanged. If $c-1\le c_-$, apply the bounded side directly or use the same upper cell argument. Thus every following cell gives at most $S+2b$ at its endpoint and $S+S^{1/4}$ throughout in local coordinates. A late original start in any later cell obeys the same bounds. This precludes $tS$ altogether, proving (3). $\square$

The [integer checks](verify_finite_mesh.py) illustrate the prefix truncations, descending ratios and recovery at a cell endpoint. They do not calculate a numerical cutoff on the base.
