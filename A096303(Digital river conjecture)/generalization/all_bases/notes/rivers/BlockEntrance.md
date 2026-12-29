# Meeting on the longest doubling cycles from base $2^{24}$

**Status.** Hand proof candidate. The computation uses [two frequency ranges](../comparison/BlockSpectrum.md) and [five scalar tests](verify_block_entrance.py), with no enumeration of radices or phase words.

For a fixed integer $e\ge0$, write $T_e(x)=x+s_b(x)+e$, where $s_b$ denotes the digit sum in base $b$. Let $m_0$ be the odd part of $b-1$. Use nonnegative starts with $x+e>0$.

**Theorem.** Suppose $x+e,y+e$ belong to the same nonzero doubling cycle modulo $m_0$ of length $\ell$. Put $P=b/\ell$. Then $T_e^i(x)=T_e^j(y)$ for some $i,j\ge0$ in either range
$$
       \boxed{\quad b\ge2^{24},\quad P<2
                      \qquad\text{or}\qquad b\ge2^{25},\quad P\le3.01 .\quad}
$$
Different labels cannot meet, since $T_e(x)+e\equiv 2(x+e)\pmod {m_0}$. In particular, when the doubling orbit fills the units modulo $b-1$ and $b-1$ is an odd prime, this covers every nonzero label from $2^{24}$. The zero label is covered separately by [AlignedZero](../../../zero_cycle/notes/AlignedZero.md).

## 1. First rotation and higher digits

Use [SignedEntrance](SignedEntrance.md) for $b\ge2^{26}$. Below that point take its negative stable lift, whose period is still $\ell$. Here are all changes to Sections 1–2 and 5–8 of that argument. Let $B_0$ be the lower radix bound in each row of [BlockSpectrum, (1)](../comparison/BlockSpectrum.md). Use the centered velocity $F=Rf$ and $C_0=1.01$ from that result. The location tolerances $e_c,e_g$ in SignedEntrance are both zero. Use its discrepancy $\delta$ from the corresponding row of BlockSpectrum, with $P\ge2$ in row two.

For the fast bound $g_*/b>\lambda-\gamma$ use this table, with $\lambda=\min_z\operatorname{avg}_i\{z-\alpha_i\}$ on the stable lift.
$$
\begin{array}{c|c|c|c|c|c|c}
 B_0&d&\lambda-\mu&\gamma&\text{seed for }d_2&
                 M_0&\text{upper bound on }w_4\\\hline
 2^{24}&39&.042&.051&.032&.532&.000270\\
 2^{25}&45&.035&.043&.033&.544&.000200
\end{array}
$$
Indeed $\lambda\ge1/2-\delta$, hence $\mu>0.42$. In [DriftPenalty](../comparison/DriftPenalty.md) take a triangle of length $\lfloor b/d\rfloor$. At $t=1.002/d$ the time loss is at most $0.001+2.5(d+1)/\sqrt{B_0}+0.58t+t^2<\lambda-\mu$. With $E=1/(3d)+36/B_0$ the spatial loss $E/(1-E)$ is smaller than $\gamma-(\lambda-\mu)$. The potential used there has $M+1<2^{34}$ throughout.

Take $k_0=4$ in the drop estimate (9) of SignedEntrance. The lower bound on $d_1$ uses $x-\log(1+x)$ at $x=0.581-2\delta$, exceeding the sum of the two radii for this $k_0$. The seed uses the same function at $0.582+2\delta$ multiplied by $(1+2\delta)/4$. For the upper bound $M_0+x$ on descent speeds we have $M_0>0.531408+2\delta$. Therefore the recursion of [DigitProfile](../comparison/DigitProfile.md) applies with four higher digits, including the same error $2620/B_0$.

Use the following parameters in millionths, with $\eta_2$ given by BlockSpectrum, (2).
$$
 \begin{array}{c|rrr}
 B_0&10^6r&10^6 h&10^6(\eta-\eta_2)\\\hline
 2^{24}&630&1170&2700\\
 2^{25}&360&830&1850
 \end{array}
$$
Use grid depth 21 and eight subdivisions for the initial gain $\min(u,1/2)/6$. The two-hit tests at $r-2/(b-1)$ hold on both rows. In the transfer use the speed bound $4.63$ and
$$
 R_*=(1.011\cdot4.63/h+800)/b,\qquad \rho=4R_*,\qquad g_0=R_*+1221/b .
$$
These satisfy $bh\ge10000$, $\rho<0.003$, $g_0<0.001$ and
$h+b(\rho+g_0)/(b-1)+1/b<\eta-\eta_2$.
The costs satisfy $a_4-w_4-r>0$ and $a_4<0.031408+\delta$. Thus the signed initial line, the reverse return, the waiting allowance and the unbounded-order argument are exactly those of SignedEntrance at order six. The size checks $16b^3+1<4b^4$ and $705b<b^5/4$ hold at the smaller endpoints. This supplies both integer conclusions of Section 1 there, including the common early exit.

## 2. The entrance inequality

Here $N\le3\cdot26^2$ by [CircularReturns](CircularReturns.md). Use the lower and upper estimates in SignedEntrance, (10), namely
$$
 \begin{split}
 G_* &= 0.5163-2\delta-\gamma-\eta-4r-10514/B_0,\\
 W_* &= w_4+r+2\eta+(30+3\cdot26^2)/B_0 .
 \end{split}
$$
These bound $(g_*-C)/b$ from below and $(C-c+N+3)/b$ from above for the integer coefficients there. Use $q=500000$, $j=3392$ in [HarmonicEntrance](HarmonicEntrance.md), with $\sigma(q,j)>0.9328$. The rows give $u$ in the weight $\exp(-u/b)$ and an upper bound on $uW_*$. Each interval includes its left endpoint.
$$
\begin{array}{c|c|c|c}
 B_0 & b/B_0 &u&uW_*\\\hline
 2^{24}&[1,9/8)&29.9&.901579\\
        &[9/8,2)&31.1&.906446\\
        &[2,4)&32.4&.809691\\\hline
 2^{25}&[1,9/8)&31.5&.897216\\
        &[9/8,2)&32.6&.894826
 \end{array}
$$
In each interval use its lower endpoint in $\eta_2$ and its upper endpoint $b_+$ in $\log(1+b_+/u)<uG_*$. The remaining tests are $qu\le B_0$, $u\ge\log q+4$. The coefficient bounds $C\le\lceil b/3\rceil$, $c+b-2\ge\lceil b/2\rceil+8$ and $g_i-c<0.68b$ follow as in SignedEntrance since $\eta<0.02$ and $d_+/b<0.175$. HarmonicEntrance now gives the theorem. $\square$
