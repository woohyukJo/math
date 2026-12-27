# Typical starts attain the exact critical speed

Use a sufficiently large base $b$, $D=b-1$, $s=s_b$ and $F(x)=x+s(x)$. On a minimal rotation orbit $\mathcal P$ in a nonzero stable doubling cycle take the first coefficient $a_*$ of macroscopic growth of the **exact** comparison and its fastest limiting speed $V=b^v$, as in [ExactAttainment](ExactAttainment.md). Write $a=a_*$. Take any fixed nonnegative clock $i$ and phase $p\in\mathcal P$ in
$$
         x(t+1)=F(x(t))+a-s(t),\qquad
                 x(t)-t+a-1\equiv2^t p\pmod D .                     \tag{1}
$$
A successful input at $i$ gives a nonnegative infinite trajectory at speed $V$.

**Theorem.** In the progression of nonnegative inputs at clock $i$ in (1), the successful set has natural density one. Every successful path has error $O_b(\log(2+t))$ about $Vt$. Two such paths with the same normalized phase $p$ agree eventually at equal clocks. If the record of tag $p$ is a miss, then at clocks zero and one **all** sufficiently large inputs in this progression are successful.

Thus a slower critical speed, if it occurs, must be visible on almost every input at each fixed clock. In particular, if $c$ is the first exact **unit** coefficient of [FirstUnitCoefficient](FirstUnitCoefficient.md), then
$$
            a_*\le c,\qquad
            a_*=c\ \Longleftrightarrow\ V=1,\qquad
            a_*<c\ \Longrightarrow\ V\le1/b .                       \tag{2}
$$
Indeed the first inequality follows by scaling a unit trajectory. The upper bound $V\le1$ and its attainment were proved in ExactAttainment. No coincidence of exact and ordered thresholds is assumed.

## 1. When a signed start gives an ordinary trajectory

In the stabilized permutation at clock length $B=b^n$ and position length $L=b^{n+v}$ take the transfer from the record of tag $p$. Use its coordinates $z,t$ as in (8) of ExactAttainment and write $H=Dn$. Suppose $z_i=H+O_b(\log n)$ at clock $i=1$ or $2$. Then this input is successful for the ordinary rule (1) at this clock.

To see this, first protect it through clock $C H$ for any fixed large $C$. Take a power $S$ above $(2C+10)H$ and at most $b(2C+10)H$. On the portion in $[0,S)$ the complement $S-1-z$ follows a reversed upper comparison with coefficient $-a$ and decreasing clock $S-1-t$. From the initial floor the [reverse bound](AnyStride.md) permits an increase only $o_b(H)$ as $n\to\infty$. If a return from above $S$ intervenes, each such deficit starts at $O_b(\log S)$ and remains $o_b(H)$ as well. Thus no negative step occurs through the stated time. In case of an earlier new record the ordinary continuation already suffices.

A later loss before the next record would require a fresh nonnegative portion starting at height at most $H+O_b(1)$ after that loss and reaching $L-O_b(1)$ by $B$. The signed transfer only changes the rule at negative inputs. For sufficiently large fixed $C$, [ExactAttainment, (4)](ExactAttainment.md) at $\epsilon=V/2$ excludes such a portion. Consequently we have an ordinary trajectory through the next record, with entry height fitting $n^{12}$. Its actual continuation in these ordinary coordinates is successful by ExactAttainment and [AlignedDeficits](AlignedDeficits.md).

## 2. Sampling the launches

For a miss $[e]$ the clock-one values
$$
                           H+Dv+a-2-F(e)
$$
run through the entire tail of the progression at clock one by increasing $n$. Each is successful by Section 1. Every large input at zero goes to a large input at one, proving the claimed assertion for the two clocks.

For an early record $(\tau,w)$ use $X=Dn$ and form
$$
 \begin{split}
 U_0&=X-2-a-F(w)-s(\tau-1),\\
 U_{j+1}&=F(U_j)-a-Dv-s(\tau-2-j)\quad (0\le j<\tau-1),\\
 U_\tau&=F(U_{\tau-1}),\qquad R(X)=U_\tau-X+1-Dv-a,\\
 Y(X)&=X+Dv+a-3-F_+(R(X)),\qquad
                    F_+(y)=y+s(\max(0,y)).
 \end{split}                                                        \tag{3}
$$
When $R(X)\ge0$ these are the signed transfer's deficit at one and its ordinary input at two, respectively, by (9) of ExactAttainment. In particular $Y(X)=X+O_b(\log X)$ is successful whenever this condition holds at a large $X$ in the progression.

The maps in (3) have exactly the form of [TypicalLaunches, (3)](TypicalLaunches.md), with fixed constants including $Dv$. Thus the exceptional sign has density zero and the image has uniformly integrable jumps in the sense of that note, Section 2. In the miss case the successful inputs at one, followed by the ordinary update to two, give the simpler change of variable there. We recall why these conclusions suffice. Following consecutive inputs in the progression of $X$, the image intervals cover the full range up to bounded initial exceptions. The upper density of heights not within distance $K$ of a successful image tends to zero as $K\to\infty$, by the jump bound and (9) of TypicalLaunches. At any fixed $K$, for each of the finitely many gaps divisible by $D$ of magnitude at most $K$, the nearby-input assertion of that note gives agreement at equal clocks outside a set of density zero. On any fixed number of initial steps the inputs tending to infinity remain nonnegative. This proves density one at clock two.

For earlier clocks use the density-zero preimage property of the bounded number of ordinary updates to two. Move to each later clock successively by taking the ordinary one-step images of the successful inputs and repeating the jump and nearby-input argument. This proves the density claim at every fixed clock. The error and equality assertions are the maximal case of ExactAttainment. $\square$

The [checks](verify_exact_attainment.py) compare (3) with direct signed steps at several relative orders. The density argument works with fixed coefficients at each base and does not assert success for an arbitrary deterministic choice of a sequence of input heights.
