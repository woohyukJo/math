# Shorter return lengths and wider intervals of exponents

In this note assume the bounded test of [FiniteBounds](../common/FiniteBounds.md). We keep $b$, the clock step $q\mid b$, phase set and coefficients fixed. Put $D=b-1$, $\rho(i)=s_b(qi)$ and $L_n=b^n/q$. Two improvements follow from averaging digit costs over a segment.

## 1. Lag tests with a smaller gap

Let $H_n=Dn+|c|+q+2$ as in FiniteBounds. The two finite lag tests there suffice with
$$
 \Delta_n=O(n^{5/2})
$$
for a suitable effective positive constant and sufficiently large starting depth. Indeed use the return estimate (3) of [GrowthGap](GrowthGap.md) at coefficient $a=c-1$. From (3) of FiniteBounds a peak $(b+1)H_n$ suffices at large $n$. Set
$$
 \ell_n=\lceil\log_b((b+1)H_n)\rceil,\qquad
 d_n=\max\left(s,\ell_n+1,\left\lceil3\ell_n/2+(|c|+q+1)/D\right\rceil\right).
$$
Use $J_n=b^{d_n}$ and $\Delta_n=2(H_{n+2}+1)J_{n+2}$. At $c$ remove a nonzero clock prefix on each length-$J_n$ block. The peak and return hold for late starts with floor $H_n$. In the lag induction this is all that is needed at $Q=b^{n-1}$ and on the subsequent blocks. Choose the starting depth large enough for $H_{n+2}+(b+1)H_{n+2}+\Delta_n\le b^{n-1}/4$. The same two-depth argument proves the lag conclusion at every greater depth.

## 2. The signed reduction for perturbations up to exponent two thirds

Under the hypotheses of [FiniteSigned](../common/FiniteSigned.md), the parameter $\beta$ in that theorem can be **any fixed $0<\beta<2/3$**. The admissible interval at $P=b^k$ is therefore
$$
 K=DP+\lambda,\qquad -P^\beta\le\lambda\le Dk/2,\qquad
 \lambda\equiv q\epsilon-1\pmod m .
$$
The same improvement applies to [SixIntervals](../../../base06/notes/SixIntervals.md), including each digit in its fixed-depth corollary.

**Proof.** Choose $\beta<\gamma<2/3$ and $H=\lceil P^\gamma\rceil$. The new late threshold is $J=O(H^{3/2})$, so $kJ=o(P)$. In the proof of FiniteSigned the initial reduction, gap, upper exits and subsequent linear bounds therefore hold as stated with this larger $\gamma$. The only remaining issue is the size at entry into the smaller word. The old proof used $H=o(U')$ and a positive gain at every single step, where $U'=U(Dk-1)$. We replace that part.

For integers $0\le A\le n$,
$$
 \frac1n\sum_{j=A}^{A+n-1}\rho(j)
 \le\frac D2\log_b n+O_{b,q}(1) . \tag{1}
$$
For each digit position $l\ge1$, the values on $qj$ have period $b^{l+1}/q$ with mean $D/2$. The units have mean $(b-q)/2$. Summing the errors from incomplete periods up to $\lfloor\log_b n\rfloor$ gives $O_b(n)$ by a geometric sum. There are only $O_{b,q}(1)$ higher positions since $qj<2qn$. This proves (1).

Write $z=y-DP$, $t_*=D L_{k-1}$ and use the desired entry clock $t=t_*+U'$. The proof of FiniteSigned gives $|z|\le C_0 H$ after the first step of the last block. Choose $N=\lceil H+2U'\rceil$. Since $N=o(P)$ and $t_*+U'+N<L_k$ for large $k$, the signed rule on $z$ with parameter $Dk-1$ and clock $u=t-t_*$ is valid over this whole preceding segment. In particular, while $z<0$,
$$
 z'=z+Dk-1+C-s_b(-1-z)-\rho(u-1).
$$
Here $C$ is the fixed added constant. For any uninterrupted negative portion on the last $n$ steps before entry, with $U'\le n\le N$, the clock indices $u-1$ range from $U'$ to $U'+n-1$. Put $\delta=\max(\gamma,1/2)$. By (1) and the state bound, its mean gain per step is at least
$$
 D(1-\gamma-\delta/2)k-O(1).
$$
This is positive of order $k$. If the run is present throughout $N$ steps, the gain exceeds $C_0H$ for large $k$. Otherwise it starts with a new negative input of size $O(k)$ from the positive branch, which is likewise insufficient for such a run. In either case it cannot end negative at the entry clock.

It remains possible that the final negative portion starts fewer than $U'$ steps before entry. Then its first magnitude is $O(k)$ and every clock sum is at most $Dk/2+O(1)$. At a negative state of size $O(k)$ the gain is at least $Dk/2-O(\log k)$, so the magnitude stays $O(k)$ until the sign changes. A negative entry exactly at the desired clock also has this bound. Positive states have their earlier upper bound $Dk+o(k)$. This suffices for $W(Dk-1)$ in every case.

For SixIntervals repeat the argument with $T=dP$, $q=1$, and center $t_*=mU'$ as in Section 3 there, with fixed $s_6(m)=C+d$. For $u$ exceeding $U'$, $s_6(mU'+u-1)$ need not equal $s_6(m)+s_6(u-1)$. Its **upper** bound by this sum is sufficient in the gain estimate. On $1\le u\le U'$ equality holds and gives the exact smaller copy. Use the same argument at $t_*=0$ for the last signed window. The endpoint nonnegativity argument there uses only the last $O(k^2)$ clocks after entry, when magnitudes on the negative side are already $O(k)$ or freshly injected. Thus both copies and the asserted uniformity in the choice of digit are preserved. $\square$

The exponent $2/3$ here comes from the length sufficient for a return by digit averaging. No optimality is claimed.
