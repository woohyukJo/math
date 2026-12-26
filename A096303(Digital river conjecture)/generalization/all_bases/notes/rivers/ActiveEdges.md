# Predictions on genuinely changing parents

Let $b\ge3$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$, and $T_e=F+e$ at fixed $e\ge0$. Use starts $x\ge0$ with $x+e>0$. A stable point has $2^\alpha\mid x+e$. Its label is the cycle of $x+e\bmod m$ under doubling. Fix a binary coloring $c$ with $c(T_e(x))=c(x)$, for example the indicator of a meeting class.

Call $x$ active if $c(x)\ne c(x+D)$. Let $k=k(x)$ count the carries when adding $D$ to $x$. Put
$$
 u(x)=\min\{T_e(x),T_e(x+D)\},\qquad
 T_e(x+D)-T_e(x)=(2-k)D .
$$
Write
$$
 J(x)=\{j:0\le j<|2-k|,\quad
             c(u(x)+jD)\ne c(u(x)+(j+1)D)\}.
 \tag{1}
$$
Every active $x$ has nonempty $J(x)$. When $k=0$, equivalently $b\mid x$, **exactly one** half changes at an active parent. The possibility of two changes at a parent of equal colors will never be used. When $k=1$ or $k=3$ the active parent has only one possible index. When $k=2$ the parent cannot be active.

## 1. A dichotomy of distinct witnesses

Fix $A\ge2$, $r\ge1$ and an integer $J\ge2$. At a cut $M$ put
$$
 H=2+e+D\lceil\log_b(M+2)\rceil,\qquad a=\lceil A\log_b H\rceil .
$$
The basic data and the extended data are
$$
 \begin{aligned}
 B(x)&=(x\bmod b^a,\ (x+e)\bmod D,\ k(x)),\\
 O(x)&=\left(B(x),\
       T_e^l(x+t)-(x+t)\ :\ 1\le l\le r,\ 0\le t\le r\right).
 \end{aligned}
 \tag{2}
$$

**Theorem.** Suppose the label has two points of different colors. For some $C=C(b,A,r,J)$ and every sufficiently large $M$, at least one of the following holds among stable active parents of this label in $(M,M+H^C)$.

1. There are two parents with $k=0$, identical extended data, and opposite changing halves.
2. For some basic data with $k\ge4$, it is impossible to select at most $J$ indices such that **each** extended data value above those basic data admits one of the selected indices belonging to $J(x)$ for **all** active parents with that extended data.

The second case has two possible causes. An intersection of the sets (1) over one extended data value may be empty. Otherwise more than $J$ indices are needed to meet all these intersections for the fixed basic data, and necessarily $k\ge J+3$. In either case at least two distinct active parents occur with the same basic data. Thus in both alternatives the witnesses include distinct points separated by at least $H^A$.

A useful weaker corollary takes no future information on falls. Either alternative 1 holds, or at some fixed basic data with $k\ge4$ there is **no single index** changing at all those active parents. The exact height of a fall may be used freely, even if it is arbitrarily large.

The difference from [EdgeChoices](EdgeChoices.md) is the restriction to genuinely changing inputs. That result allows both inequalities at one input, where the parent colors then agree. Here the cost of excluding that explanation is the extra obstruction involving downward jumps. No unconditional assertion that the first alternative always occurs is made.

## 2. A controller and its stopping problem

For an edge with left endpoint $x$, the signed list of children consists of the left endpoints
$$
 u(x)+jD,\qquad 0\le j<|2-k(x)| .
$$
There are no children at $k=2$. Every child is strictly larger than $x$, and the shifted phase of a child modulo $D$ is twice that of $x$. A controller with $S$ states selects a child and a new state as a deterministic function of the current state and the extended data. At fixed basic data at most $J$ indices are available, across all states and extended data. The menu may vary with the basic data and with the cut. The controller stops at $k=2$. Inconsistent or unused observations can be given arbitrary valid choices, keeping the menu bound.

We prove a stronger stopping statement. There is a segment of $(M,M+H^C)$, with $C$ also allowed to depend on $S$, that **no** selected path can traverse. In particular no selected path can consist of active parents throughout the test interval. If both alternatives in Section 1 fail, a controller with one state selects a member of (1) at every stable active parent on this label. There is then a path of active parents traversing the segment. Indeed pass $M+10H$ on both differently colored orbits, reach stability and a common phase modulo $D$ in at most $\alpha+D$ extra steps, and take any change on the progression of spacing $D$ between the two points. For large $H$ it is below $M+10(\alpha+D+3)H$. Start the segment past that bound. All later selected parents would remain active and advance strictly. This proves the claimed implication.

The same stopping statement permits a signed rule with the orientation $c(x+D)-c(x)$ as state if it predicts an index whose change has orientation $\operatorname{sgn}(2-k)$ times the incoming orientation. There is always such an index by telescoping. This extra convention makes the orientation update deterministic. A new unobserved sign cannot simply be supplied to the controller at every step.

## 3. A finite test for signed paths

We need the following version of [EdgeChoices, Sections 2–3](EdgeChoices.md). For a fixed positive integer $R$ take at most $R$ rows, each with a local drift and a starting left endpoint depending on a common variable $U$ by
$$
 d_j(U)=a_j+DU,\qquad y_j(U)=c_j+DU,\qquad a_j,c_j\ge0.
 \tag{3}
$$
There are constants $L,N_*,\eta>0$ depending only on $b,R$ such that, for $0\le U<L$, at least a fraction $\eta$ of the options kill **all** signed paths from **all** these endpoints within $N_*$ steps. Path steps use the row's drift. Larger $L$ are permitted, with the same lower fraction and horizon.

To see this, first note that the finite shrinking word of EdgeChoices works without any sign restriction. Every child edge has both endpoints between the two images of its parent, even for a falling edge. Taking the full progression between the extreme images at each clock thus bounds every signed path. The shrinking word there brings that progression to diameter zero.

For clarity, the ordinary reference from each $y_j$ in (3) has coordinates at clocks $i=0,1,\ldots$ of the form
$$
 Z_{j,i}=c_j+i a_j+(i+1)DU+\sum_{l<i}s(Z_{j,l}).
$$
The first coefficient $D$ is prime to $b$, so the general array in [JointDigits, Section 1](JointDigits.md) applies, with clock zero as its first column. At clock zero the possible vertices are within $D$ of the reference. Treat one row at a time. If the preceding constraints through clock $h-1$ have probability at least $\theta>0$, require the next reference at clocks $0,\ldots,h-1$ to stay more than $D+hDk$ from both ends of its $b^k$-block. For sufficiently large fixed $k$ this costs at most $\theta/2$ by the uniform marginals, since $h(2D+2hDk+2)/b^k$ tends to zero. All possible vertices are within $D+hDk$ at clock $h$, by induction using the extreme image bound. Append the shrinking word at clock $h$ on that reference. JointDigits gives a positive lower probability for the combined event uniformly over the intercepts. Start at $h=0$ and repeat a fixed number of times. This proves (3)'s assertion.

A particular use has fixed entrance offsets $v$ in a new block and drift $d=d_*+DU$. Their basic data are known independently of $U$ when the block origin is divisible by $b^a$ and its shifted residue equals $d\bmod D$. For the first step the possible children lie in the menu of at most $J$ positions
$$
 \min(F(v),F(v+D))+d_*+jD+DU .
 \tag{4}
$$
If $k(v)=2$ no step is possible. Applying (3) to (4) kills a fixed positive fraction of a bounded list of entrance tests, in fact all members of that list simultaneously for a positive fraction of drift choices. This use requires room for the first step and the fixed horizon inside the block.

## 4. Reducing the number of possible paths

We use consecutive blocks as in [IndividualWords, Sections 2–3](IndividualWords.md). A block of exponent $k_i$ and local drift $d_i$ has width $b^{k_i}$. For the next block choose
$$
 1\le \tau\le L,\qquad
 k_{i+1}=k_i+\tau,\qquad d_{i+1}=d_i+1-D\tau .
 \tag{5}
$$
Every origin $Y_i$ is divisible by $b^a$ and $Y_i+e\equiv d_i\bmod D$. At a junction $Y=Y_{i+1}$ the exact valuation is $k_{i+1}$. We arrange $k_i\ge a$, $d_i\ge4D(k_i+1)$ and $d_i+Dk_i+D\le2H$. The bounds and placement are verified below.

Carry a list of selected paths at first entrance to block $i$, specified by offset and state. Initially use all offsets below $2H$ and all states. A step at a parent $x$ with $x+D<Y$ is computed locally, except for the controller's observations near the end. Every such step has size between $d_i$ and $2d_i$. Until the last $(2r+4)d_i+2D$ positions, all observations can be computed in the current block, so the path is determined. Within that last part enumerate the menu possibilities until the path stops, enters the next block, or reaches an input
$$
 Y-D\le x<Y .
 \tag{6}
$$
For branches avoiding (6), both endpoint images at each step use the old drift. The basic data are known locally even when the observations are not, so the number of possible new entrance offsets from one old path is at most
$$
 R_1=J^{2r+10}.
$$
Indeed there are at most $2r+9$ further steps. Enumeration can ignore state updates because the menus already cover every state. Every entrance offset is below $2H$.

By (4), for each old path, a fraction at least $\eta$ of the possible $\tau$ kill its entire list of entrances avoiding (6). Fix a common $L$ and $\eta$ from (3) for $J R_1$ rows. The options (5) give a progression in reverse order. Choose $\tau$ by averaging. With this choice made, all previous observations, including those at (6), can be resolved from the two blocks alone. Their fixed lengths in steps cannot reach a second boundary. A path that actually encounters (6) is covered by at most $DS$ possible pairs of position and state there, irrespective of the number of old entrances. After fixing $\tau$, each such pair has at most one continuation. All its child positions are at or beyond $Y$, because $T_e(Y-D)>Y$ by the local lower bound.

Consequently, if there were $n_i$ paths, at most
$$
 (1-\eta)n_i+DS \tag{7}
$$
need be retained. Deletion here includes paths certain to die in the first fixed number of steps inside the new block. That fact is independent of all later choices. Each other old path supplies at most one actual continuation once $\tau$ is fixed.

Use a second, predetermined increment $L+1-\tau$ to proceed to the following block. It needs no deletion argument and cannot increase the count. After
$$
 t=\lceil 3\eta^{-1}\log(4HS+2)\rceil
$$
such pairs of increments at most $R_2=\lceil DS/\eta\rceil+2$ paths remain, since the initial count was at most $2HS$. Both the resulting exponent $k_{2t}=k_0+t(L+1)$ and the change $d_{2t}-d_0=2t-Dt(L+1)$ are fixed independently of the choices inside the pairs.

## 5. Handling the last straddling inputs

Choose a fixed last menu length $L_f$ by (3) for $J R_1 R_2$ rows. For the final increment $\tau=1,\ldots,L_f$, the surviving nonstraddling lists can therefore all be killed simultaneously by at least one choice. A straddle (6) would leave a gap in this argument. We reserve an independent variation of the initial drift to close it.

Let $k=k_{2t}+\tau$, $d=d_{2t}+1-D\tau$ be the last exponent and drift. At (6), write $x=Y-u$ with $1\le u\le D$. The two image offsets from $Y$ are
$$
 d+Dk-2u,\qquad d+2D-2u .
$$
For large $H$ the second is smaller. The basic data are $(-u\bmod b^a,\ d-u\bmod D,\ k)$. For specified $\tau$ they are independent of all earlier choices, including variation of $d_0$ in a fixed residue modulo $D$. The possible first child offsets therefore lie in a fixed menu
$$
 d+2D-2u+jD,\qquad 0\le j<k-2,
 \tag{8}
$$
with at most $J$ indices for each $u,\tau$.

Vary $d_0$ by $DU$ starting at a fixed sufficiently large lower value. The final drift in each alternative increases by $DU$, and so does every offset (8). Apply (3) once to the at most $D J L_f$ rows, **including every last alternative**. This uses a fixed number $L_0$ of possible initial drifts. Choose one for which all these rows die. This choice is made **before** the averaging steps in Section 4. Those steps do not alter the final exponent or the final drift at any specified $\tau$.

Now perform Section 4 and choose a last increment killing all the nonstraddling lists. Every straddling possibility is already covered by (8). There is no path through the last block.

## 6. Placement and bounds

Take $k_0=a$ and let $k_{\max}=a+t(L+1)+L_f$. Write $A_0=U_* b^K$ for the first multiple of $b^K$ above $M+20(\alpha+D+3)H$, with
$$
 K=k_{\max}+8D(k_{\max}+L_0+2)+10 .
$$
Put $E=e+s(U_*)$ and use
$$
 d_0=E+6D(k_{\max}+1)+DU,\qquad 0\le U<L_0 .
$$
All $d_i$ exceed $4D(k_i+1)$ by (5), and $E\le H+O_b(1)$ for large $H$. All exponents and the excesses over $E$ are $O_{b,A,r,J,S}(\log H)$, so the asserted upper bounds hold. Block widths are at least $H^2$, which contains every fixed test horizon and every observation beyond a boundary for large $H$.

For the last prefix use the base-$b$ repunit with $d_{\rm last}-E$ digits. Earlier prefixes are $V_i=V_{i+1}b^{\tau_{i+1}}-1$ where $\tau_{i+1}=k_{i+1}-k_i$. They have nonzero last digits. The origins $Y_i=A_0+V_i b^{k_i}$ are consecutive as required, and the construction fits in $[A_0,A_0+b^K)$ since $d_{\rm last}-E+k_{\rm last}+1<K$. The nonzero last digit gives the exact valuation used in Section 5. The digit decomposition gives $T_e(Y_i+v)=Y_i+T_{d_i}(v)$ for $0\le v<b^{k_i}$. Thus all locally computed choices hold at the physical positions, including relative observations crossing one junction.

Take $C$ sufficiently large to contain this placement with a margin of $10(r+\alpha+D+3)H$ on the right. Ordinary and selected advances below that upper bound are at most $2H$ for large $H$, by digit length. Every selected path coming from below $Y_0$ is included at an offset below $2H$. Section 5 therefore proves the stopping statement and hence the theorem. $\square$

## 7. What this leaves open

Neither signed incidences nor inactive double changes produce a contradiction by themselves. A genuine fall can carry a transition at a position depending on information not available to the controller. In particular the theorem has no estimate ruling out a changing position that ranges over an unbounded fraction of a long downward interval. The number of indices in a menu is fixed before increasing $M$. The exact location of the nontrivial ambiguity, at $k=0$ or at $k\ge4$, is unresolved.

The [finite checks](verify_active_carries.py) enumerate the image extrema for both signs of the update. The [large-carry construction](HighCarryMeetings.md) separately merges all straddling pairs in selected parameter families. It does not handle an arbitrary moving choice of a fall.
