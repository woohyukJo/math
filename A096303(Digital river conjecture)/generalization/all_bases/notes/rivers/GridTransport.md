# Injectivity between neighboring coefficients of the grid comparison

Use a sufficiently large base $b$, $D=b-1$, $s=s_b$, and a nonzero negative stable cycle $\mathcal P$ of length $\ell$, with $\sigma$ doubling on it. Use $C$ and $K=(\Xi+\Lambda)b/\log b$ as in [UniformGrid](UniformGrid.md). All statements at large orders take the base first, then the order. No lower bound on a cycle moment is needed.

In [GridDescent](GridDescent.md) the number of outputs decreases weakly as the order increases. Here the eventual number **increases weakly with the coefficient** on a band of length proportional to $K$. The actual next comparison is injective on the preceding output set. Consequently a large rank required by even one exceptional path at some arbitrarily high orders would have to occur at **every** sufficiently large order, at **all** the coefficients in a later band, even restricting to very narrow intervals of inputs.

## 1. The comparison and the band

Put
$$
 B=b^n,\qquad V=B/b,\qquad
 S_n(y)=\lfloor y/B\rfloor+s(y\bmod B),\qquad
             1.05K\le L\le1.47K .
$$
Use all integers in the indicated band. At coefficient $C+L$ use the following comparison **without holding the clock**:
$$
 y(0)=z,\qquad y(t+1)=y(t)+S_n(y(t))+C+L-s(t),\qquad
       M_{n,L}(z)=y(B)-2B .
$$
Its input domain $\mathcal D_{n,L}$ consists of the integers $z$ with
$$
 \begin{split}
   &-mV\le z\le-(m-1)V
      \quad\text{for some integer }\lceil0.51K\rceil\le m\le\lfloor0.97K\rfloor,\\
   & z+C+L-1\bmod D\in\mathcal P .
 \end{split}
$$
Write $\mathcal V_{n,L}=M_{n,L}(\mathcal D_{n,L})$. This is the output of GridDescent with a subtraction of $2B$. The hypotheses there hold uniformly with fixed margins since $(L-m)/K$ lies between $0.08$ and $0.96$. Thus $|\mathcal V_{n,L}|$ is eventually a fixed integer $R_L$ by that note and UniformGrid. Take all height cutoffs simultaneously for the finite band at the given base.

**Theorem.** For neighbors $L,L+1$ in this band and all sufficiently large $n$,
$$
 \mathcal V_{n,L}\subseteq\mathcal D_{n,L+1},\qquad
          M_{n,L+1}\text{ is injective on }\mathcal V_{n,L}.          \tag{1}
$$
For every fixed $\delta>0$, at sufficiently large bases and orders, each of these images at $L$ is contained in
$$
           \left| -z/V-(2K-L)\right|<\delta K.                       \tag{2}
$$
Consequently $R_L\le R_{L+1}$. If $A<L$ are in the band, $R_A$ is bounded above even by the number of outputs at $L$ with inputs in the much smaller interval (2), using the center $2K-L$ there. In this last statement take (2) first at $L-1$ with half the margin, and use $1<\delta K/2$.

In particular $R_A=o(K\ell)$ uniformly up to the penultimate index. To see this use at most $2\delta K+3$ grid cells at $A+1$. The bound of UniformGrid on their union is $(2\delta K+4)\ell+O(\ell/((\Xi+\Lambda)^2\log b))$. Its error is $o(K\ell)$. Let $\delta$ decrease after this bound.

## 2. Why every lower output is used

For $Z=LB+z$ apply the always advancing version of [HarmonicSteps](HarmonicSteps.md), with $J=L-1$ and initial remainder $B+z$. This remainder is at least $B/2$, since $K=o(b)$. For $X=(L-1)/K$ we are strictly inside $(1,3/2)$. Thus there are two removals, the last at clock $(2-X+o(1))KV$, and the final remainder is
$$
                            B-(2-X+o(1))KV .
$$
Indeed the first removal takes $o(KV)$ clocks, and the parameter after the last one tends to $2(X-1)$ in the sense of the same uniform asymptotics. Use (4) there for the final remainder. The extension to all cycles is [UniformHarmonic](../comparison/UniformHarmonic.md). The original $y(B)$ is one $B$ plus that remainder. This proves (2) and the interval inclusion. The output phase for the next $L+1$ is
$$
              M_{n,L}(z)+C+L\equiv
                        2^B(z+C+L-1)\pmod D .                       \tag{3}
$$

Now use the parent order $n+1$ with **the same $L$**. Denote its full trajectory by $Y$. At its cut $2B$ the exact identity (9) of GridDescent gives
$$
                  Y(2B)=B+U_{n,L}(z')=3B+v,\qquad
                              v\in\mathcal V_{n,L}.                 \tag{4}
$$
Here $z'=Y(B)-B$ may be replaced by the congruent input at the interval end allowed in Section 3 of that note. This does not change the state at $2B$. The argument uses the union of the indicated cells.

The rest of the parent computation is deterministic. Its total number of different outputs is $R_L=|\mathcal V_{n,L}|$. Hence **all** $v\in\mathcal V_{n,L}$ occur in (4), and trajectories with different such values cannot coincide at any common clock from $2B$ through $bB$.

On the following $B$ inputs subtract $3B$ in position and $2B$ in time. The new rule has coefficient $C+L+1$. Indeed
$$
 S_{n+1}(3B+x)=3+S_n(x),\qquad s(2B+t)=2+s(t)
$$
for $0\le 3B+x<bB$, $0\le t<B$. The local trajectory starting at $v$ stays in $[-B,3B)$ by the two-removal estimate above and the negative excursion bound in HarmonicSteps. These coordinates are therefore valid by first crossing. We obtain
$$
                         Y(3B)=5B+M_{n,L+1}(v) .
$$
Distinct $v$ give distinct states at $3B$. This proves (1). The argument applies to the **whole image**, including outputs not supplied by the grid points themselves. $\square$

## 3. Phase counts and simultaneous choices of order

Put $a_n=(b^n-1)/D$. Label each input by the adjusted initial phase $\sigma^{a_n}(z+C+L-1\bmod D)$. Let $R_L(p)$ count different outputs with this adjusted phase $p$ at sufficiently large $n$. This is well defined. The adjustment is constant across (4) since $a_{n+1}=B+a_n$ and the input phase advances by $B$ steps on the first cell. Replacing an endpoint input preserves its phase. Outputs from distinct phases cannot coincide by (3). Thus the surjection and injectivity from (4) give equality of each adjusted count at consecutive orders.

For **every** eventual residue $v$ of $b^n\bmod\ell$,
$$
                          R_L(p)\le R_{L+1}(\sigma^v p).            \tag{5}
$$
This is (1) with (3) on such orders. At a fixed base the order can now be chosen independently for each comparison of integers in (5). No such freedom is claimed for a single physical path.

For example write $\ell=gu$ with $g$ supported on primes dividing $b$ and $(u,b)=1$. For any $k$ consecutive increases of $L$, (5) transfers a lower bound to every phase shifted by $v_0 k+jD v_0$, $0\le j\le k$, where $v_0=0\bmod g$ and $v_0=1\bmod u$. Indeed both $v_0$ and $bv_0$ are eventual residues. For $k\ge u/\gcd(u,D)-1$ these include the whole coset of the subgroup generated by $Dv_0$.

## 4. A necessary rank in a narrow interval

Consider [AdjacentVisits](AdjacentVisits.md) for the same cycle. Use
$$
    I=\{\lceil0.80K\rceil,\ldots,\lfloor0.89K\rfloor\},\qquad
      N=|I|-1,\qquad t_h=\ell/\gcd(\ell,1+D b^{h-1}).
$$
Write $F_h$ for the number of distinct exit offsets of paths avoiding the early table through the prescribed list of physical blocks there. Put
$$
                    L_*=\lfloor1.43K\rfloor+2,\qquad R=R_{L_*}.
$$
For all sufficiently large bases and orders,
$$
                       \boxed{F_h N\min(N,t_h)\le 900 R^2.}         \tag{6}
$$

Here are the details of the constant. In [SeparatingStates, Sections 3–4](SeparatingStates.md), use **twelve** auxiliary indices with disjoint small fixed intervals around their separating depths. Take
$$
                         A_i=\lfloor(1.08+i/48)K\rfloor,
                                  \quad 1\le i\le12 .                \tag{7}
$$
These points are strictly between $1.06$ and $1.43$ in units of $K$. The intervals exist by strict decrease of the separating depth, and the proofs use only fixed interior margins. Let $E_n$ be the count in (6) of that note with the indices (7).

All regular witnesses together for this union contribute at most $3R$. In fact they pass the index $\lfloor1.43K\rfloor$ with remainder at least half a cell. The next visit gives a negative input for $L_*$ with $m/K=0.57+o(1)$, and the following visit uses one of its $R$ outputs. The common-visit argument in Section 2 there allows at most three parents per output over the disjoint intervals. Each remaining witness needs all twelve visits at the preceding order. Each such visit can be used at most three times, again by the diameter bound and the separated output ranges. Thus
$$
                         E_n\le 3R+ E_{n-1}/4 .
$$
This gives $E_n\le4R$ eventually since the counts are integral. For any one fixed index in the application, the same count over its regular paths and the twelve earlier visits gives at most $3R+E_{n-1}/4\le4R$ distinct separating outputs. These are the same estimates as in Sections 3–4 of SeparatingStates with the rank in (1) in place of the upper count there. UniformGrid verifies the estimates for all cycles.

Finally apply Section 3 of AdjacentVisits at $A=\lfloor1.35K\rfloor$. The first case uses at most $R_A\le R$ outputs. In the second case the first visit to $A-3$ is a separating output from index $A-4$, in a fixed compact positive range. This uses at most $4R$ values by the preceding paragraph and determines the first visit to $A$. Thus $|\mathcal A_h|\le5R$, giving (6) by the factor 36 of AdjacentVisits.

Suppose the original label has at least two permanent classes at some drift. Then there must be a failure at arbitrarily large heights with $t_h=\ell$. Otherwise [PhaseBridge](PhaseBridge.md) on a progression giving this period, as in AdjacentVisits, merges every fixed collection of starts. Thus for **every** integer $1.44K\le L\le1.47K$ and every sufficiently large order the comparison at $C+L$ has at least
$$
                     \frac{\sqrt{N\min(N,\ell)}}{30}                 \tag{8}
$$
different outputs on the input set (2) intersected with $\mathcal D_{n,L}$. This holds for every fixed $\delta>0$ once the base is sufficiently large in terms of $\delta$. Use (6) to bound $R$ from below, then (1)–(2) at $L-1$. In particular an upper bound below (8) at even one of these coefficients on an unbounded sequence of orders suffices for coalescence at all drifts on the label. The argument gives no effective height cutoff for using a single finite test.

At bounded period (8) grows on the order of $\sqrt K$, while the available upper bound is $o(K)$. Closing this gap is open. The [integer checks](verify_grid_transport.py) test the exact three-cell charts, adjusted rotations, and the counts of distinct images used in the argument.
