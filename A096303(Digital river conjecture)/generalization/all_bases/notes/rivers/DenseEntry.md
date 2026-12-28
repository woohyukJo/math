# Counting independent fast failures and using an early table on dense heights

**Status.** Conditional full meeting criterion, for fixed $b\ge128$. This gives an alternative to requiring a usable terminal program and table coverage at the very same height. It uses different smaller drifts on different pairs of early records. The common early condition, coefficient restrictions and the final lead graph remain. The lower passage one unit above the first fast line follows from [MeshTracking](../comparison/MeshTracking.md).

Fix $D=b-1=2^\alpha m$ with $m$ odd, $F(x)=x+s_b(x)$ and $T_e=F+e$. On a nonzero doubling label $\mathcal R$ of period $\ell$ use the negative stable lift and its orbits from [BothSpeeds](BothSpeeds.md). Let $\sigma$ be doubling. The coefficients $c_i,g_i$ are the exact finite-peak and first speed-$b$ coefficients on orbit $i$. Write $P=b^h$, $Q=P/b$, $R=Q/b$.

## 1. A criterion without an assumption about the set of failed fast launches

Use the following hypotheses.

* Take the numerical assumptions and common early test of BothSpeeds, with $N$ tested blocks and width $W\ge2$. If $\Delta\ge2$, require absence of its residual event (5) for all sufficiently large heights. This last condition is empty for $\Delta\le1$.
* For every possible post-hold orbit $i$ with $v_i=C-c_i>0$ use (1) of [ShortRelease](ShortRelease.md) on that orbit. Set
$$
                   J_i=g_{i-1}-c_i-2,\qquad
       K_0=\lceil23b/40\rceil-5,\qquad 1\le K_i\le K_0,\qquad
                    K_i+5+2/b\le(1-\rho)b-J_i .                        \tag{1}
$$
Here $K_i$ is a graph length, distinct from the column count in BothSpeeds. Take $\rho=0.30$ throughout, or $\rho=0.285$ when $128\le b<640$. In the latter range [FastDelay, Section 4](../comparison/FastDelay.md) has certified slack greater than $0.0168$ starting with allowance $0.30$. Thus (3) there holds with terminal factor $0.285$ and unchanged entry allowance, and can be iterated, increasing the clock cutoff in its delayed version. The same replacement in the low bounds of WideFast and FastChains leaves their original $K_0$ valid.

For a possible failure we have the following **consequence** on the preceding orbit. If the stabilized list at $g_{i-1}$ has no hit, every tag has a miss, so (6) of BothSpeeds is impossible. Otherwise [MeshTracking](../comparison/MeshTracking.md) proves that ordinary launches at $g_{i-1}+1$ from clock zero and height between $Q/20$ and $(b-J_i-1)Q$ reach the latter target without a negative output by clock $(b-J_i-1)R+1<Q$. Thus no extra lower hypothesis at that coefficient is needed.

In these tests one can omit from consideration any post-hold orbit ruled out by the phase conditions (6) in BothSpeeds, provided the exclusion holds on all sufficiently large orders. In particular orbits with no possible unsuccessful unit launch need not be included.

Write $m_{i-1}$ for the number of records in the stabilized list on that preceding orbit at $g_{i-1}$. One can use an upper bound, such as the smaller of $3|\mathcal P_{i-1}|$ and $D/2$, by [WideFast](../comparison/WideFast.md). Form the numbers
$$
      \mathcal L=\sum_i\frac{m_{i-1}}{K_i},\qquad
      n_h=\min\left(N,\frac{\ell}{\gcd(\ell,1+DQ)}\right),
                 \qquad \bar n=\lim_{M\to\infty}\frac1M\sum_{h\le M} n_h .
$$
The sum over $i$ uses just the orbits still under consideration. The last limit is the mean on a finite eventual period.

**Theorem.** The lower natural density of heights with coverage of the common early table on all the allowed physical entrances is at least
$$
                        \boxed{\quad(\bar n-\mathcal L)/N .\quad}    \tag{2}
$$
Here and below a negative lower bound can be replaced by zero. No independence between failures is asserted. In particular if $\bar n>\mathcal L$, the number of permanent meeting classes satisfies
$$
                      N_e(\mathcal R)\le \alpha(E)                  \tag{3}
$$
at every nonnegative integer drift $e$, where $\alpha(E)$ is the independence number of the finite graph in Section 4 below. A complete graph proves the full meeting assertion on the label. For example, this holds if every two leads differ by at least $\ell-1$. The weaker bound $N_e(\mathcal R)\le\ell$ requires no lead separation.

The subtraction of $\mathcal L$ in (2) uses the fact that **each distinct tested phase costs a different terminating component**, proved next. The use of $\bar n$ permits a different order of the rotation at different heights.

## 2. A narrow endpoint follows the fast comparison

Consider a failing path at some large height, in the consecutive physical blocks of [LaunchRectangles](LaunchRectangles.md). In block $j$ put $q=j+v_i$ as in BothSpeeds and take its post-hold normalized parameter $p_j$. Put $p=\sigma^{qQ}p_j$. By [ShortRelease, (3)](ShortRelease.md) the depth at $(q-1)Q$ is in $(P-2R,P)$. In the fast test of BothSpeeds at column zero, remove $(q-2)Q$ in time and $J_iQ$ in position. There is an ordinary comparison at $g_{i-1}$ through $Q$, without a hold. Its endpoint belongs to
$$
                         ((b-J_i)Q-2R,\ (b-J_i)Q).
$$
Now subtract one more $Q$ in position, on the last nonnegative excess. If this excess was present throughout from initial height at least $Q/20$, MeshTracking would give a hold by the observation, a contradiction. Otherwise it starts at height at most $Q/20$, allowing also a later crossing of size $O_b(h)$. We have a comparison $X$ at $g_{i-1}+1$ below the indicated target throughout its portion, with terminal height
$$
             (b-J_i-1-2/b)Q<X(Q)<(b-J_i-1)Q.                       \tag{4}
$$
An earlier hit of the target in this excess is impossible since it would be a hold. Its normalized parameter is $\sigma^{-2Q-1}p$ and the terminal phase is
$$
                             \sigma^{-Q-1}p.                        \tag{5}
$$
These identities follow by the actual digit costs on both removed prefixes. A hold at the observation itself is not being counted in (5).

Use [FastChains](../comparison/FastChains.md) at $n=h-2$, $B=Q$, $S=R$, $d=b$, on that orbit. Since $J_i\ge1$, (1) and (4) give its intermediate condition. The chain from cut two terminates after at least $K_i$ transitions. Write $l$ for the index of the **last high cut before the first low one** in that chain. The record at $l$ has no successor.

## 3. A terminating record specifies the final phase

We give the separation argument since counting individual witnesses in (4) would allow the same component to be used many times. Consider two occurrences with the same terminating record at a fixed height and on the same orbit. This fixes $i$ and $J=J_i$. Let $t=b-l$. Remove $lS$ in time and $(l-1)B$ in position from the cut through the observation. The starting height in these coordinates is fixed by the record and is at least $7B/8-O_b(h)$. For a hit use the signed updates through its cut, which are independent of $l$. By the reverse estimate in FastChains the position stays above the removed pivot. All spatial and clock prefixes add through the remaining inputs. There is therefore a **single** ordinary trajectory $Y$ at $g_{i-1}$, observed at duration $tS$, with
$$
                         t-J-2/b<Y(tS)/B<t-J .                     \tag{6}
$$
In particular $t-J\ge1$.

If distinct durations are possible for arbitrarily large orders, pass to fixed $t_1<t_2$ and a limiting record of the longer trajectory. Here the states and running maxima have the same limit. Use the weight $r=e^{-4.7/b}$, allowed by [FastDelay, (5)](../comparison/FastDelay.md) since $g_{i-1}-c_{i-1}\le0.68b$. In units $S,B$ the cumulative mass of the state increases at most by the cumulative time mass. With $s=t_2-t_1$ the increment required by (6) is at least
$$
             r^{t_1-J}\left(V_r(s)-r^{s-1}
                                       \big(1-V_r(1-2/b)\big)\right).
$$
The available mass is $r^{t_1}V_r(s)$. But
$$
       1-V_r(1-2/b)=\frac{r^{b-2}(1+r)}{L_r}<1-r,\qquad
                      V_r(s)\ge1,\quad J\ge1 .
$$
Indeed $2r^{b-2}<1-r^b$ at this weight. This is a strict contradiction. Thus $l$ is fixed by that record, and the terminal value and phase (5) agree.

For one failing physical trajectory the $N$ phases $p$ visit $n_h$ distinct elements since the action is conjugate to $\sigma^{1+DQ}$ by LaunchRectangles. By (5) they therefore require $n_h$ distinct terminating records over the preceding orbits. Two terminating records on the same orbit lie in different components of the partial function. Each such component costs at least $K_i$ missing vertices in the $K_i$th image, as in FastChains. Writing $Z_{i-1,h-2}$ for its loss as a function of the tested length, we have
$$
       n_h\ \mathbf1_{\{\text{some failing entrance at }h\}}
           \le\sum_i Z_{i-1,h-2}(K_i)/K_i .
$$
Take upper means on the right using (3) of FastChains. On covered heights $n_h\le N$, so subtraction from the mean $\bar n$ proves (2).

## 4. From coverage to ordinary meeting classes

Use the common early condition at $C$ with constants $I,M$ of [WeightedBridge](WeightedBridge.md). Form the table from ordinary starts on the stable lift, at clock zero or one that give no initial loss, or at any clock through $I$ from height at least $M$, always with height at most $h^{12}$. Require the actual ordinary comparison through the hit. There is one stabilized early pair $(\tau,w)$ per deadline tag. Here are the details of applying [RankIntervals, Section 1](RankIntervals.md) to this version.

Every start of the table reaches $Q$ by clock $Q$. Indeed the short-loss alternative would have occurred before the prescribed hit and at a bounded clock. At each matched cut $lQ$, the cap of WeightedBridge gives a positive excess at most $O_b(h)$ if present. After a hit the deficit is at most $D(h-1)+o_b(h)$ by the reverse bound. The first two local updates recover a negative deficit or give a large positive entry on the second step. An ordinary nonnegative start at clock zero or one that gives a short loss restarts at a large height by clock $I$, by the signed formula below the pivot. These restarts and the inherited heights are $O_b(h)$, and the common early test is available again. Thus each successive level is attained by its clock, with an ordinary last portion allowed in the smaller table. No preceding cell can have hit that next level by the same upper cap. The bounded pairs project identically and the finite lists stabilize by inclusion. The preceding records also project from the penultimate cell, so the signed transfer is a permutation. The positive-lead collisions in [SupportedRecords, Section 5](../comparison/SupportedRecords.md) give uniqueness. Every tag occurs by taking a fixed large representative. This argument covers the restarts used in the physical last block as well.

Write $E$ for this list of $\ell$ pairs and $\chi_i=2^{\tau_i}(1-C-\tau_i-w_i)\bmod m$ for their distinct physical exit phases. For $\tau_i<\tau_j$ join $i,j$ if some $1\le k\le\tau_j-\tau_i$ satisfies $2^k\chi_i=\chi_j\bmod m$. This is the graph of [LeadGraph](LeadGraph.md), whose density-one assertion holds at any fixed base.

To check its coverage hypothesis choose any fixed integer $a_*>e$ with $a_*\equiv1-C\bmod D$. Use its natural exit problem at exponent $(P+H-C-a_*)/D$. The last block of width $P^2$ has coefficient $C$ and the required preceding blocks are present because $N+2<b-1$ by LaunchRectangles. The earlier inputs below $P+H-C$ reach them in the required stable phase and offset range by the same preceding-prefix digit bound. Hence at every sufficiently large covered height all these inputs visit the specified early points. If $\bar n>\mathcal L$, this happens with positive lower density. The density-one simultaneous pair exclusions of LeadGraph therefore give (3) for every $e$. This uses no assumption about the distribution of the more restrictive all-at-once placements of PhaseBridge. $\square$

The [checks](verify_short_release.py) verify the strict mass separation, corrected phases and the mean rotation count. The argument does not show that the early leads actually make the graph complete, or that all the comparison hypotheses are automatic.

## 5. An explicit range where the counting condition is automatic

The following coefficient range suffices without any further choice of graph lengths, digit weights or orders of rotations. Let the $c_i$ all belong to $\{c,c+1\}$, with minimum $c$, take $C=c+1\le\lceil b/3\rceil$, and suppose
$$
     c\ge-D/5,\qquad
     0.22b\le g_i-c\le0.60b,\qquad
                    \max_i g_i-\min_i g_i\le0.08b .                 \tag{7}
$$
Assume the common early condition at $C$. Then $\bar n>\mathcal L$ for some admissible choice in Section 1, and (3) holds. In particular a complete lead graph implies coalescence for the full label for every drift. There is no separate lower test at $g_i+1$.

We prove the numerical assertion. Use $W=2$, $p=\min_i(g_i-c)$ and $K_i=K$ common. In the test of LaunchRectangles we need
$$
        L_r r^p\le1,\qquad r^{-N-2}+r^b<1+r^2,\qquad N+6\le b .
$$
The remaining fast margin $c+D-1\ge\lceil b/2\rceil+8$ follows from (7). ShortRelease applies on the post-hold orbits, where $c_i=c$. We need only consider the case of $\Delta=1$. If there are no pre-hold orbits left the counting conclusion holds immediately. Also any pre-hold orbit with $g_i\ge\lfloor b/2\rfloor+3$ can be omitted. The fast input in BothSpeeds on it would reach $(b-J_{i+1})Q$ by clock $(b-J_{i+1})R+1<Q$ by ZeroLeadRows, contradicting the required observation.

For $b\ge1024$ take the following choices.
$$
\begin{array}{c|ccc}
       p/b & r & N & K\\ \hline
       [0.22,0.34) & 0.98   & 24 &\lfloor0.27b\rfloor\\
       [0.34,0.48) & 0.9866 & 48 &\lfloor0.13b\rfloor\\
       [0.48,0.60] & 0.99   & 65 &\lfloor0.095b\rfloor
\end{array}
$$
The weight tests use $L_r\le1/(1-r)$ and their worst endpoints at $b=1024$. In (1) use $J_i\le (\min(p/b+0.08,0.60))b-2$. For the rotation count note that $s_h=1+Db^{h-1}$ satisfies $s_{h+1}=bs_h-D$, so consecutive $s_h$ are relatively prime. Consequently
$$
               \bar n\ge\min(\sqrt\ell,(N+1)/2).
$$
Indeed the uncapped consecutive orders have product at least $\ell$, and if one is capped at $N$ the other still contributes at least one. In each row $\mathcal L\le 3\ell/K$ is less than both lower bounds, by $\ell<b$ and the displayed floors.

For $128\le b<1024$ the [certificate](verify_short_release.py) checks all the integer $p$ in (7), using
$$
            K=\left\lfloor(1-\rho)b
                       -\min\big(\lfloor0.60b\rfloor,p+\lfloor0.08b\rfloor\big)
                         -3-2/b\right\rfloor .
$$
The two weight inequalities and the rotation mean are tested with rational enclosures and integers. The check covers 195702 coefficient cases and 7692 nonzero cycles. On each label the sum of multiplicities is bounded first by $\min(3u,\lfloor D/2\rfloor)$ per orbit, with $u$ the orbit size. When needed, for each orbit of preceding tags, maximize over all integers $6\le a\le\lfloor b/2\rfloor+2$ the **minimum** over its phases $d$ of
$$
             1+\mathbf1_{2v\le D+a-1}
                  +\mathbf1_{0<2v\le a-1},\qquad v=[a-1-d]_D .
$$
The brackets denote least nonnegative residues. Multiply by $u$ and sum over the orbits. This is valid by (3) of WideFast, the preceding exclusion of higher coefficients, and the lower bound six in PhaseCharge. The two orbits for a tag and its predecessor are distinct in some bases. Using all preceding orbits once accounts for this permutation. These are arithmetic checks on possible coefficients, independent of the conjecture. In particular the script does **not** assert that the actual coefficients lie in (7). $\square$
