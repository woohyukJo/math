# A sparse set of signed orders at the first coefficient

Use a fixed sufficiently large base $b$, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$ and one minimal rotation orbit $\mathcal P$ of a nonzero stable cycle. Put $c=c_{\mathcal P}$ as in [FirstUnitCoefficient](FirstUnitCoefficient.md). A successful ordinary start at coefficient $c$ stays nonnegative forever and has asymptotic speed one. Use the ordinary comparison
$$
 x'=F(x)+c-s(t),\qquad x-t+c-1\equiv 2^t p\bmod D,\quad p\in\mathcal P.
$$
The exact signed comparison of order $h$ replaces $s(x)$ on a negative input by $Dh-1-s(-1-x)$.

The order parameter in this note is
$$
             h=b^L+L+1,\qquad H=Dh,\qquad Y=D b^L .                 \tag{1}
$$
A density-one assertion here is **in $L$**, so (1) still selects a sparse set of orders $h$. We use this freedom for three conclusions.

1. From any fixed finite family of negative starts at fixed clocks, the signed comparison joins a successful ordinary path immediately after one update, for a density-one set of $L$. This applies also when the record of $p$ at $c$ is early.
2. Suppose the record of $p$ is a miss. From clock zero and any $x\ge-5H/4$ in the chart there are, at these orders, only finitely many possible obstructions to joining a successful ordinary path. They are **fixed ordinary infinite survivors** at clocks zero or one. The possible list is independent of $L$.
3. In the search over powers after the displaced interval in [OneGapRecursion](OneGapRecursion.md), **two successive miss phases** force a successful power no later than the second test. This result uses the same signed order for the different powers. It does not require a density-one assertion on neighbors of the sparse orders.

The second conclusion concerns joining the ordinary path at a specified clock, up to the first exit through the top of the signed chart. It does not identify an infinite survivor with a successful path.

## 1. Reflection into the ordinary rule

The special orders in (1) satisfy $H=Y+D+DL$. For $0\le r<Y$,
$$
       s(Y-1-r)=D-1+DL-s(r),\qquad
       F(Y-1-r)=H-2-F(r).                                          \tag{2}
$$
The complement identity is valid through the whole range because $Y-1$ has top digit $D-1$ and every lower digit maximal. Consequently a negative signed input $x\in[-Y,-1]$ has the **same output** as the ordinary input $Y+x$. Their phases also agree since $Y\equiv0\bmod D$.

We will use (2) directly for large ordinary starts at a miss phase, and a different consequence of (1) for bounded negative starts. In the latter case $x=-1-r$ with $r$ fixed gives after one step
$$
                x'= Y+DL+D+c-2-s(t)-F(r).                          \tag{3}
$$
Sampling these heights is different from sampling unrestricted integers in [TypicalLaunches](TypicalLaunches.md), because the leading block in (3) changes with $L$.

## 2. Typical offsets above a moving prefix

**Lemma.** At every fixed clock $t$ and phase $p$, for a density-one subset of the nonnegative $v$ with $v-t+c-1\equiv2^tp\bmod D$, the input $Y+v$ at that clock is successful for **every** $L$ such that $b^L\ge (1+v)^2$. Here $Y=D b^L$. Density is taken in the indicated progression of offsets $v$.

For the proof it suffices to give the stronger range $b^L\ge C_t(1+v)$ for some constant $C_t$ at each fixed clock. On any fixed initial number of ordinary steps that stay in the prefix $Y$, the offsets have the exact recurrence
$$
                         v'=F(v)+D+c-s(t).                         \tag{4}
$$
For every fixed number of steps and every fixed bound on changes in the starting offset, inputs tending to infinity stay in this prefix uniformly if $b^L\ge 3(1+v)$. Indeed the total changes on those steps are $O_b(1+\log v)$, with constants allowed to depend on the chosen finite interval.

Recall two facts from TypicalLaunches, Sections 1–3. For a fixed sequence of additive terms, two ordinary recursions $v'=F(v)+a_i$ begun at the same clock with a fixed gap in $D\mathbb Z$ agree after a finite number of steps for a density-one set of initial offsets. More precisely, the upper density of disagreement after a fixed number of steps tends to zero as that number increases. This also holds on any fixed residue progression by restriction. Secondly, for a fixed list
$$
  V_0=X+a_0',\qquad V_{i+1}=F(V_i)+a_{i+1}',
$$
the functions $V_q$ and
$$
       \Phi(X)=X+u_1-F_+(V_q-X+u_0),\qquad
       F_+(z)=z+s(\max(0,z)),\qquad q\ge1,                          \tag{5}
$$
have the density-zero preimage property and uniformly integrable jumps for a fixed positive progression step. They are $X+O_b(1+\log X)$. In (5), $V_q-X+u_0<0$ occurs on a set of density zero. All additive constants are fixed in this statement.

We recall how the argument with nearby starts works uniformly in the prefix. Suppose that on a fixed progression of $X$ outside a density-zero set we have successful starts $Y+\Phi(X)$ at a fixed clock for all $b^L\ge C(1+X)$, with the appropriate phases. One may also use $V_q$ instead of $\Phi$. By [TypicalLaunches, (9)](TypicalLaunches.md), the upper density of offsets not within a fixed distance $K$ of these successful offsets tends to zero as $K\to\infty$. Impose $b^L\ge(2C+3)(1+v)$. For fixed $K$ and large $v$, every such nearby image used for $v$ has $X\le 2v$, by the additive error bound. The finite-window comparison of (4) is independent of $L$. At fixed $K$ the finite union over gaps in $D\mathbb Z$ of magnitude at most $K$ has upper density of failure tending to zero with the observation length. A meeting with the successful start in this window works for every allowed prefix simultaneously. Thus the exceptional set for the uniform assertion has density zero. The order of the proof is to fix $K$ and the window first, let the offset bound tend to infinity, then increase the window and finally $K$.

We supply the required successful starts at clock two. If the record of $p$ is a miss, all sufficiently large starts of the right phase at clock one are successful by [RecordLaunches, Section 2](RecordLaunches.md). Apply (4) for one step and the preceding argument. Otherwise write $(\tau,w_*)$ for its early record. Take $X$ through positive multiples of $D$ and put $H_*=Y+X$. Use the construction in [RecordLaunches, Section 3](RecordLaunches.md) at signed order $H_*/D$. On its bounded list of deficit steps all values are $Y+X+O_b(1+\log X)$ when $b^L\ge 3(1+X)$. This follows inductively because their digit sums are $D$ plus the digit sums of the offsets. Explicitly remove $Y$ from those deficits and write
$$
 \begin{split}
 V_0&=X-2-c-F(w_*)-s(\tau-1),\\
 V_{i+1}&=F(V_i)+D-c-s(\tau-2-i) \quad(0\le i<\tau-1),\\
 V_\tau&=F(V_{\tau-1})+D .
 \end{split}
$$
The penultimate small deficit and the clock-two height are then
$$
       W=V_\tau-X+1-c,\qquad
       Y+\Phi(X)=Y+X+c-3-F_+(W).
$$
This is (5). Outside a density-zero exceptional set, $W\ge0$ and the clock-two height is successful by RecordLaunches. The original order $H_*/D$ grows uniformly and the bounded list of digits fits simultaneously for every prefix in the indicated range. This gives the lemma at clock two.

For each earlier clock use its finitely many steps of (4) to clock two and the density-zero preimage property of $V_q$. For each subsequent clock use the images of the successful offsets at the preceding clock under one step of (4) and the nearby-start argument above. Increasing the constant $C_t$ at each of these finitely many steps is harmless. This proves the lemma. $\square$

For each fixed negative input and clock in (3), the offset there is $DL$ plus a fixed integer in the required residue class. The lemma applies for a density-one set of $L$ because this is a progression of step $D$, and $(1+v)^2\le b^L$ eventually. Finite intersections prove the first conclusion. This argument also permits any fixed additional multiple of $D$ at the specified negative input, and works simultaneously for any finite list of neighboring signed orders $h+j$ by adding $Dj$ to the offset in (3). Such a translation of the order is used here only for fixed inputs.

### The neighboring transfers also succeed at the sparse orders

The density-one assertions in [OneGapRecursion, Sections 2–4](OneGapRecursion.md) hold simultaneously on a density-one set of $L$ when $N+1=h$ in (1). This requires a separate argument, since a general density-one set of orders need not contain any of (1).

In fact the only density input there is [TypicalLaunches, Section 4](TypicalLaunches.md) at finitely many translated orders. For a fixed integer shift $j$, put $H_*=D(h+j)=Y+X$, $X=D(L+1+j)$. The short passage in that proof, from any of the finitely many speed-$b$ records $(\tau,w_*)$, again has every large deficit of the form $Y+X+O_b(1+\log X)$. Its offset equations are
$$
 \begin{split}
 V_0&=X-2D-2-c-F(w_*)-s(\tau-1),\\
 V_{i+1}&=F(V_i)-D-c-s(\tau-2-i)\quad(0\le i<\tau-1),\\
 V_\tau&=F(V_{\tau-1})+D .
 \end{split}
$$
Indeed the first two lines in the original large variables use $-2D$, and applying $F$ to $Y+V_i$ adds $D$ to the low update. With these $V_i$ the small deficit and the clock-two height are exactly $W$ and $Y+\Phi(X)$ as above. The low formula is of type (5) with different fixed constants. The exception $W<0$ has density zero in $L$. The previous lemma provides a density-zero set of failed offsets in the required progression at clock two. Its preimage under this new $\Phi$ has density zero by TypicalLaunches, Section 2, and $b^L\ge(1+\Phi(X))^2$ eventually. Hence this shifted signed transition also reaches the successful ordinary path. The deterministic conclusion of TypicalLaunches, Section 4, now applies. Finite intersections over the shifts and records prove the assertion, including the interfaces (8)–(11) of OneGapRecursion at these orders.

## 3. The remaining exceptions on a miss phase

Fix a phase $p$ whose record at $c$ is a miss. Choose $M$ such that every ordinary start at clock zero or one in that phase with height at least $M$ is successful. Such a bound exists by RecordLaunches. For each of the finitely many smaller nonnegative inputs at these two clocks use its unboosted ordinary orbit. If it ever becomes negative, include its first negative state and clock in the finite family of Section 2. These are fixed integers. For the density-one set of $L$ there the signed continuation joins a successful ordinary path after that negative update. The bounded initial segment up to this join fits in the chart at all large orders. If the finite input stays nonnegative forever but is unsuccessful, keep it on an exceptional list.

Start now at clock zero from any input $-5H/4\le x<b^h$. A nonnegative input is already covered. For $-Y+M\le x<0$ use (2) to join a successful ordinary start immediately. For a smaller input the first output satisfies
$$
                    x_1\ge -H/4-O_b(1+\log H)\ge -Y+M .
$$
This follows from the signed formula, including $|x|\le5H/4$. If $x_1<0$ use (2) at clock one. Otherwise use the ordinary assertion at that clock. Thus the only remaining obstructions are the fixed list of ordinary infinite survivors just described. All joins starting from $|x|\le O_b(h^2)$ occur by a bounded clock with height $O_b(h^2)$, with the bound uniform over those inputs. When using the reflected ordinary input itself as the starting height, it is at most $Y$.

A fixed infinite survivor at clock zero or one satisfies
$$
                 x((b-1)V)\longrightarrow\infty
                     \quad\text{as }V=b^l\to\infty .                \tag{6}
$$
Indeed, on the following $V$ clocks, removal of the prefix $(b-1)V$ gives ordinary coefficient $c-D\le-\lceil D/2\rceil-3$. If the entry is bounded along a subsequence, the peak is bounded by [SpeedB, Section 1](SpeedB.md) at this coefficient. But then a clock with digit sum greater than twice that bound plus $|c-D|+1$ forces a negative output. Such a clock lies in $[0,V)$ for all sufficiently large $V$. This proves (6) simultaneously on a finite list. The argument does not rule out that list.

## 4. Two successive miss phases after the release

Use [OneGapRecursion, Section 1](OneGapRecursion.md) with $N+1=h$ given by (1), $B=b^N$, $R=B/b$, $X(t)=z(R+t)$, and let $p$ be the phase at relative clock zero in its $c+1$ comparison. Assume (1) of that note and the corresponding negative entry bound $X(Q)\ge-5H/4$. In [LagThreshold, Section 6](LagThreshold.md) this sharper lower bound follows from the stated fresh deficit $Dn+O_b(1)$ and [AnyStride, (2)](AnyStride.md). Fix the finite range of $m$ at the given base.

Before any first successful test the next power $V=Q,bQ,\ldots,R$ has $X(V)\le JV/b$, and a negative value is at least $-4H/3$. For the latter assertion each fresh deficit in the whole interval is at most $H+O_b(1)$ and each reversed coefficient after the clock complement is bounded above independently of the order. More directly one may complement the entire clock below $B$ in the original rule for $z$, giving coefficient $1-(c+2)-D$. With the sharp initial floor $Dn+O_b(1)$ in the application, the bound is $H+o_b(H)$. If only the weaker initial bound $-5H/4$ is used, enlarge the constant to $4/3$ on the subsequent inputs. The proof of Section 3 applies unchanged with $4/3$.

At $V$, the clock prefix removal leaves a signed $c$ comparison with phase $2^Vp$. Suppose this phase has a miss record. At large orders from the density-one set in $L$, Section 3 therefore applies. Any successful ordinary start gives the continuing case of (4) in OneGapRecursion. For clarity, a reflected start, a fixed-clock join from a small input or a start in the polynomial range uses [FirstUnitCoefficient, (2)](FirstUnitCoefficient.md). For an ordinary start above that range use [LinearClasses, Section 1](../rivers/LinearClasses.md) from $X(V)\le JV/b$. In both cases a successful path must have the indicated record. Otherwise the gap at the decisive cut there delays all crossings and gives the small bound also at the next power $bV$. At each subsequent power the same gap argument preserves a gap of a fixed positive fraction, contradicting asymptotic speed one. This is the continuation argument of [RecordLaunches, Section 4](RecordLaunches.md). Both test horizons $d=b-1,b-2$ leave enough cells for the decisive cut.

If this test fails, its result at $bV$ when $V<R$ must consequently be a member of the finite survivor list at relative clock $(b-1)V$. By (6) its value tends to infinity uniformly on that list. If $2^{bV}p$ also has a miss record, this is a successful ordinary start at the next test by RecordLaunches, hence that test succeeds. Thus any pair of successive miss phases among the tested powers forces success by the second of them. This applies simultaneously even for paths whose earlier test phases had early records.

The order selection is essential. The statement for arbitrary inputs at the special reflected order does not automatically extend to its neighbors. Also, if all the relevant phases have early records, the positive large inputs at these powers are not covered by the reflection argument for miss phases. The [integer checks](verify_one_gap_sparse.py) test the reflection, the high-prefix updates the two alternative clock-two formulas and the preservation of simultaneous inverse equations below.

## 5. An explicit alternative for finitely many negative inputs

For miss phases there is also a purely integer construction for the assertion about a finite family of fixed negative inputs. It gives arbitrarily large $L$ rather than a density statement. The construction of the simultaneous preimages itself works at every phase.

Prescribe finitely many triples $(t,r,p)$ with $t,r\ge0$, $-1-r-t+c-1\equiv 2^tp\bmod D$. There are arbitrarily large $L$ such that all the ordinary states $Y-1-r$ at their respective clocks $t$ can be reached from ordinary starts at clock zero of phases $p$ and heights $Y-O_b(L)$, where the implicit constant can depend on the prescribed list. By (2), at the next step they have the same outputs as the negative inputs. At a miss phase their original starts are successful by RecordLaunches.

To prove this write the ordinary positions as $Y-1-V_i$ at clocks $i=0,\ldots,t$ and put $A=D(L+1)+c-1$. We want finite lists ending at $V_t=r$ with
$$
         F(V_i)=V_{i+1}+A-s(i),\qquad
              V_i\equiv c-2-i-2^ip\bmod D.                         \tag{7}
$$
Start with any large $L$ and the prescribed last terms. We extend one list by one place at the left at a time, preserving the already constructed equations for every list. For this choose $q\ge1$ with $b^q$ larger than every prescribed clock. For a large $l$ write
$$
        W=(b^q-1)b^l,\qquad s(jW)=Dq\quad(1\le j<b^q).
$$
Indeed $j(b^q-1)=(j-1)b^q+(b^q-j)$ gives the complement identity. Increase $A$ by $W+Dq$, an allowed multiple of $D$, and each existing $V_i$ in each list by $(t-i)W$. As long as all old $V_i$ are below $b^l$, every existing equation in (7) is preserved, because the left and right sides acquire exactly $(t-i)W+Dq$. All terminal values and congruences are preserved as well.

For the new input at clock $i$ in the chosen list put $j=t-i>0$, $C=V_{i+1}+A-s(i)$ using the **old** values, and $v=c-2-i-2^ip$. Then $C\equiv 2v\bmod D$. Choose a sufficiently large $f\ge0$ with $f\equiv-1-v\bmod D$, and set
$$
       l=\frac{C+2+F(f)}D-\nu_b(j),\qquad
                        V_i^{\rm new}=jW-1-f .
$$
This $l$ is integral, and as $f$ grows it exceeds the digit lengths of $f$ and all the previously assigned values. The new input has the prescribed residue. Complementing the last $l+\nu_b(j)$ digits gives
$$
        F(jW-1-f)=jW+Dq+D(l+\nu_b(j))-2-F(f)
                 =jW+Dq+C .
$$
This is exactly the new right-hand side of (7). Induction constructs the whole family. Each completed input is $O_b(L)$ since $F(v)\ge v$ and the list lengths are fixed. Taking $L$ sufficiently large gives $0\le V_i<Y$ throughout, which validates the original complement calculation. The construction can begin above any requested lower bound on $L$.
