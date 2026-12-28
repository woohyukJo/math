# A wide starting interval and a bound on the number of fast records

**Status.** Hand proof at a fixed $b\ge128$, using the digit-mass inequalities of [FastDelay](FastDelay.md). No distribution assumption on the doubling label is needed. This note strengthens a necessary condition for failure of the full meeting criterion. Its second result, on the size of a record list, does not need the coefficient gap hypothesis.

Fix $D=b-1$, $s=s_b$, $F(x)=x+s(x)$. On one minimal rotation orbit of a nonzero stable doubling cycle use the exact rule
$$
              x'=F(x)+a-s(t),\qquad x-t+a-1\equiv2^t p\bmod D.
$$
Write $c$ for the exact finite-peak threshold, $g$ for the first coefficient for speed $b$, $S=b^n$ and $B=bS$. Put $\theta=7/8$.

## 1. Wide initial positions at $g$

Assume $g-c\le 17b/25$. For every nonnegative portion at $g$ entering at any clock from height at most $\theta B$, present at $dS$ with $4\le d\le b$, we have for all sufficiently large orders
$$
 \boxed{\quad
     x(dS)\le (3+0.30 b)B
       \quad\text{or a continuing fast record at }(dS,dB).
       \quad}                                                      \tag{1}
$$
The continuing record is from [SupportedRecords](SupportedRecords.md) on this orbit. In that case the terminal height is $dB+O_b(n)$. Up to the endpoint the peak is at most $dB+O_b(n)$ in the continuing case and at most $(3+0.30b)B$ in the small case.

**Proof.** The core of the argument is to use the first cell to reduce the allowed excess from $\theta B$ to $0.24B$, and the second to reduce it to $O_b(n)$. Use the two mass estimates with parameter range (5) of FastDelay.

Through $S$ a first hit of $B$ is later than $jS/b$ for $j=\lfloor0.111b\rfloor$. At the weak weight $r$ with parameter $0.95b^2$ we have $r^b>1-0.041$. The mass still to be covered above $\theta$ is at least $\lfloor b/8\rfloor r^D/L_r$, which is greater than $j/L_r$ since $(1/8-1/128)\cdot0.959>0.111$. The clock mass through $j/b$ is at most $j/L_r$. Apply FastDelay, (6), and compactness.

From each crossing above $B$ remove $B$ in position and $jS/b$ in time. The coefficient is $g+1-j$ on nonnegative excesses below $B$, and each begins at $O_b(n)$. Take $r=\exp(-4.7/b)$ now. This weight satisfies (5) since
$$
      L_r\ge b(1-e^{-4.7})/4.7>e^{4.7\cdot0.68},
                \qquad \log L_r\le\log b .
$$
For the limiting peak in units of $B$ the mass is at most
$$
        r^{j-1}\le e^{-4.7(0.111-2/128)}
                        <1-e^{-4.7(0.24-1/128)}\le V_r(0.24).
$$
Thus the peak through $S$ is at most $1.24 B$ and no excess can leave the chart. The estimates include a partial last portion.

The one-cell cap of FastDelay, Section 2, works from $0.24B$ for every $b\ge128$. Indeed $1.042(0.24+0.68+4/128)<1$. On the next cell remove the matched prefixes $S,B$. The inherited excess fits this allowance and all fresh crossings are of order $O_b(n)$. An original entry in this later cell starts below the pivot. We therefore have peak at most $2B+O_b(n)$ through $2S$.

At $3S$ apply the last-cell projection of FastDelay, Section 5, over the pivot $2B$. A hit of $3B$ by its clock or a miss with deficit at most $n^5$ gives a continuing record by the signed permutations. Their bounded lead and the caps on successive cells give the asserted peak and terminal estimates. Otherwise every later crossing of $3B$ has delay $\gg_b n^4$ from the cut and excess $O_b(n)$ on entry. Use the delayed bound of FastDelay after removing $3S,3B$. It gives the small bound in (1) on every such portion, precluding any exit through $bB$. This proves (1). $\square$

## 2. At most half as many records as the base minus one

Without the hypothesis on $g-c$, let $\mathcal D$ be the stabilized fast records at $g$ on the chosen orbit, including all misses, zero leads and strictly positive leads. We claim
$$
                             |\mathcal D|\le D/2 .                 \tag{2}
$$
This is a bound **per minimal orbit**. Write the full period as $\ell=Gu$, with $G$ dividing a power of $b$ and $(b,u)=1$. The orbit contains $u$ tags. We have $u\le D/2$. For even $D$ this follows from the odd part of $D$. For odd $D$ the integer $u$ is odd and divides the even order of the unit group on the reduced denominator, so twice $u$ divides that order.

Write $m_*$ for the common number of records per tag. By SupportedRecords it is at most three, with at most one among misses and positive leads together, since $g\le\lceil b/2\rceil+8$. For a zero lead write $d$ for the preceding phase. As in [ZeroLeadRows](../rivers/ZeroLeadRows.md), a last input $bS-1-v$ requires
$$
       v\equiv g-1-d\bmod D,\qquad
       F(v)\le D+g-1,\qquad w=D+g-1-F(v)                           \tag{3}
$$
with $w$ the overshoot. The set of preceding phases is a minimal rotation orbit of the same size $u$.

If $m_*\ge2$ each preceding phase must allow a zero lead, so the half-open interval
$$
                           [g,(D+g-1)/2)                            \tag{4}
$$
must be avoided. We show $u\le D/4$. Suppose otherwise. With even $D$ its odd part must be $D/2$ and the reduced denominator is $D/2$ as well, since it exceeds $D/4$. Here reduced denominator means $D/\gcd(D,d)$. The orbit then consists of twice every unit modulo $D/2$, since its size exceeds half that modulus and divides the group order. The modulus is an odd prime power, as an element having the full order is impossible with two odd prime divisors by the Chinese remainder theorem. There are two consecutive even integers in (4), and at least one is twice a unit.

With odd $D$ the reduced denominator must be $D$, since $2u>D/2$. As the group order is an even multiple of $u$, it must equal $2u$. It has only one factor of two, so $D=p^r$ for an odd prime $p$. The preceding phases are a coset of a subgroup of order $u$ and index two, the inverse image of one of the two square classes modulo $p$. Indeed the reduction kernel has odd order, so lies in the subgroup, and in the field the nonzero squares have index two and are contained in any index-two subgroup.

There are more than $2\sqrt D+1$ consecutive integers in (4). Its length is at least $D/4-19/4$ since $g\le D/2+8.5$, which suffices at $D\ge127$ even after rounding. For $r\ge2$ this includes a full residue system modulo $p$. For $r=1$, an interval of this length cannot lie in just one nonzero square class. For a direct proof let $\chi$ take the values $1,-1$ on the nonzero squares and nonsquares and zero at zero. Take integer intervals $I,J$ of size $\lfloor\sqrt p\rfloor+1$ whose sum lies inside (4). A single class would give
$$
   |I|^2 |J|^2\le |I|\sum_{t\bmod p}
                  \left(\sum_{j\in J}\chi(t+j)\right)^2
                  \le |I|p|J| ,
$$
impossible. The cross sum for different shifts is $-1$ since the ratio of the two shifted arguments runs through the field except one at the nonzero denominators. This proves the assertion for multiplicity two.

For $m_*=3$ we need two distinct zero leads at each tag. In (3) the least representative $v_0$ of $g-1-d$ must satisfy $1\le v_0\le(g-1)/2$. Indeed $v_0=0$ excludes $D$ by $F(D)=2D$, and for $v_0>0$ the next representative has $F(v_0+D)=D+2v_0$. A third representative is too large. Therefore every preceding phase belongs to
$$
                       I=[(g-1)/2,g-1).
$$
Its length $w$ is at most $D/4+4$. For even $D$ there are at most $w/2+1\le D/6$ stable representatives inside. For odd $D$ and $G\ge6$ we already have $u\le D/6$. For odd $D$ and odd $G\ge3$ the period $Gu$ is odd and divides an even group order at most $D$, giving the same bound.

It remains to consider $G=1,2,4$. Every preceding phase $d$ and its image $2^G d\bmod D$ belong to $I$. The interval $2^G I$ can meet at most $1,2,6$ translates of $I$ by multiples of $D$, respectively, since $(2^G+1)w/D$ is less than the corresponding integer. Each inverse interval has length $w/2^G$. The resulting bounds $w/2+1$, $2(w/4+1)$ and $6(w/16+1)$ are all at most $D/6$ for $D\ge127$. Thus $3u\le D/2$ as required. $\square$

## 3. The stronger test before a physical hold

In [BothSpeeds, (6)](../rivers/BothSpeeds.md) the fast launches at every listed column can now be required to exceed $7Q/8$, with **no reduction in the number of columns**. Here $Q$ has the notation of that note.

Indeed its inequality (9) sharpens to $w_0>P-1.05Q$. At the same weak weight,
$$
 L_r\big(1-V_r(1-1.05/b)\big)
      = r^{b-1}+r^{b-2}\big(1-V_r(0.95)\big).
$$
Each interval of length $b^{-2}$ in the suffix coordinate has mass at least $r^{2D}/b^2$. Hence $1-V_r(0.95)\ge(0.05-1/b^2)r^{2D}$, and
$$
                  0.959\big(1+(0.05-1/128^2)0.959^2\big)>1 .
$$
This contradicts the mass available before the hold, as there. With the new $w_0$ the lower endpoint of (10) there becomes $(b-J_i-k-1.05)Q$. For integer $k<\lceil0.70b-J_i-4\rceil$, we have $k\le0.70b-J_i-4.1$ since all differences are in tenths. The new endpoint thus exceeds $(3+0.30 b)Q$. In (1) use the time scale $R$ and position scale $Q$. The integer number of remaining cells is at least four. The small outcome is excluded by this lower bound, and the continuing one by the same upper endpoint as before. This proves the stronger restriction. $\square$

The [checks](verify_wide_fast.py) verify the weight constants and the phase restrictions for zero leads, and compare the multiplicity bound with direct counts on a finite range. The proof of (2) is independent of that range.
