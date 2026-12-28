# A simultaneous lift from an interval below one spatial power

**Status.** Fixed-base hand argument conditional on a unit line, two gap bounds and one representative in a specified interval. We need a launch **below** a power rather than several multiples above the preceding power as in [MiddleLaunches](MiddleLaunches.md). A deterministic agreement at that power permits a different successful comparison for each subsequent prefix. No density theorem for a sequence of selected inputs is used.

Write $b\ge128$, $D=b-1$, $s=s_b$ and $F(x)=x+s(x)$. Let $\mathcal P$ be a single minimal rotation orbit of the stable lift of a nonzero doubling cycle and $\sigma$ the doubling map. Write $c$ for its local exact finite-peak threshold, $a$ for its first actual unit line coefficient, and $g$ for its first speed-$b$ coefficient. We apply the result when the unit line has the strict support and unique records of [UnitWeights](UnitWeights.md). Assume
$$
 \begin{gathered}
      0\le a-c\le2,\qquad a\le\lceil b/3\rceil,\quad
      g-a\ge39,\quad g-c\le0.38b,\qquad
          g-c\ge4,\\
            \sigma^{-1}\mathcal P\ \cap\
                        [g+4,(D+g-1)/2)\ne\varnothing .              \tag{1}
 \end{gathered}
$$
Here and below a coefficient $A$ on a clock $t$ uses the normalized phase $x-t+A-1\equiv2^t p\bmod D$ with $p\in\mathcal P$. Take any $0\le m\le 2-(a-c)$.

**Theorem.** There is an unbounded set of heights $h$, chosen independently of the orbit and of $m$, for which the following holds with $M=b^h$. At coefficient $a+m$ take an ordinary clock-zero start $x$ in
$$
                              5M/b\le x\le 6M/b.                     \tag{2}
$$
It stays nonnegative forever. For every power $V=b^n\ge bM$ and every $1\le d\le b$ with $d>m$, its position $z$ satisfies
$$
                        z(dV)\ge(d-m)V-O_b(n^4).                  \tag{3}
$$
For $m=0$ all these starts are successful at $a$, meaning infinite nonnegative continuation with speed one. Height cutoffs are allowed to depend on the fixed data. The same heights work for any finite collection of orbits satisfying (1).

## 1. Two fast tests on this orbit

First, every sufficiently large clock-zero launch at $g$ succeeds at speed $b$, by [FixedBaseWindows](../rivers/FixedBaseWindows.md). In particular at any sufficiently large powers $S$ with spatial scale $bS$ it has height at least $i bS-O_b((\log S)^4)$ at clock $iS$ for $1\le i\le b$ by [FastDelay](FastDelay.md), uniformly even in a varying large launch.

Second, the lower simple-target test of [NextFastTable, Section 1](NextFastTable.md) holds at $g+4$ and the next two coefficients from a sufficiently large positive input at clocks zero, one or two. At $g+4$ there is a single signed record per tag as in Section 2 there, and its Section 3 agreement from $\delta P$ through $0.30P$ holds for every fixed $\delta>0$, with $P$ the spatial scale. To justify this when $g$ itself has **no hit**, use the finite bracket in [FastTrialGap, Section 5](FastTrialGap.md). When its test succeeds at $f$, the construction of Section 1 there, also for the smaller deficit tested in Section 5, gives all the witnesses of [FractionalTracking](FractionalTracking.md) at speed $b$. Thus signed lower passage holds from $f+4$ on, including at $g+4$. For a fallback $g\ge\lfloor b/2\rfloor+2$ use [ZeroLeadRows, Section 2](../rivers/ZeroLeadRows.md) directly on positive inputs. For the signed table an initial deficit below $1.5D n$ at spatial order $n$ is repaired within two steps as in NextFastTable. The same reasoning works if there is a hit.

For the table projection $g+4\le\lfloor b/2\rfloor+7$ is within [FastBand](FastBand.md). The phase in (1) excludes a zero lead at the following tag at $g+4$, giving uniqueness by the signed permutations. The initial enlarged cell estimate uses only
$$
                     1.042(0.30+0.38+8/128)<1
$$
at the weak weight of FastDelay. Hence the entire proof of the two-cell agreement in NextFastTable applies.

## 2. A signed observation before the cut

Take any large integer $l$ and set $B=b^l$, $k=b-7$, $Y=kB$. Choose every $h$ with
$$
                     0.01B\le L=Dl+k+kB-Dh\le0.02B .              \tag{4}
$$
These intervals have length $0.01 B/D+O(1)$ and $h\asymp_b B$. At signed order $h$, clock length $M/b$ and coefficient $A=a+m+1-D$, consider the rule $z'=z+\sigma_h(z)+A-s(t)$, with $\sigma_h(z)=s(z)$ on nonnegative inputs and $Dh-1-s(-1-z)$ below zero. Two trajectories with common normalized parameter and
$$
               -Dh-o_b(h)\le z\le O_b(h)
                    \quad\text{on the last }h^2\text{ inputs}      \tag{5}
$$
agree at the deadline.

Here is the proof, using just three words of [WrapWindows, (2)](../rivers/WrapWindows.md). Choose a fixed integer $v$ of units digit two and $s(v)=g+6+k-A-D=g+5+k-a-m$. Use the time prefixes $U=b^{h-1-l}-1-v+j$, $j=0,1,2$, followed by $l$ low digits. These words are within (5) for all large $h$. In position $w=Y+z$ the rule has target $Y$ and successive coefficients
$$
                        Dh-Dl-k+A-s(U)=g+6-j .
$$
The reset parameter is (4) and the word indices are $q=6,5,4$. The phase expression is unchanged and the removed clocks are multiples of $B$. At the start $L/2\le w\le Y+2Dl$ by the initial range calculation of [FixedFastTransfer, Section 1](../rivers/FixedFastTransfer.md). In brief, negative inputs have the required bound from (5), and in the preceding $h$ clocks the high clock cost $Dh-O_b(l)$ ends an old positive run and limits fresh positive values to $2Dl$. Resets give $L+O_b(l)$ and there is retention up to $o_b(B)$ between resets by [AnyStride](AnyStride.md).

Each word through $q=5$ has a hit by $kB/b+1$ by Section 1. If a second hit occurs, its separation from the preceding reset exceeds $0.85B$. Indeed the weak weight $r_0$ of FastDelay satisfies $r_0^b>0.959$. In first-digit units the required mass on that portion is at least $(k-1)r_0^{k-1}$ and the available mass in duration $\nu B$ at most $r_0^{-q}(b\nu+2)$. If a reset after the second hit fits, its terminal position is at most $0.03B$. On excesses above $\lceil0.02b\rceil B/b$ remove the clock prefix $\lfloor0.85b\rfloor B/b$ to get coefficient below $c$. All entries have size $O_b(l)$ and the bound is linear by [ExactFloor](ExactFloor.md). This also excludes a third hit.

For word six the output is at most $(4+0.30 b)B$, or at least $Y$. Indeed if there is no second hit, remove $7B/b$ in time and $B$ in space after the reset. A large positive excess above $B/20$ already present at this clock is a successful start at $g$ by Section 1. Its lower bound by the endpoint is $(b-7)B-o_b(B)$ **above** the pivot, impossible. Otherwise use [WideFast](WideFast.md) from a small entry, allowing a later crossing. Its continuing alternative is excluded in the same way. A second hit at the last output gives the stated high alternative.

From a high input in word five the reset at zero gives another hit by $kB/b+1$, and the separation bound applies. From the other range the first hit in word five takes more than $0.54 B$ clocks. Use the weak estimate with required mass at least $(k-\lceil4+0.30b\rceil)r_0^{k-1}$ in the same units. Any reset at or after that time gives the bound $0.03B$ just proved, now removing $\lfloor0.54 b\rfloor B/b$. The cost check is $0.38b+6+\lceil0.02 b\rceil<\lfloor0.54b\rfloor$. Thus in word four every input is in the positive interval of Section 1. The common two-cell observation occurs before $Y$, proving the signed agreement.

## 3. Agreement at the unit scale

Start in (2) at any of clocks zero through two at $a+m$. Apply [UnitMesh](UnitMesh.md) with trial upper endpoint $a$. Its weight can be $r=0.915$. Indeed $a-c\le2$ and $g-a\ge39$ give the margins there, using $L_r\le1/(1-r)$ and $L_r>11$ for $b\ge128$. Thus $a+4$ and every higher coefficient have the signed lower test. The upper coefficients in the first two units after $a$ are not assumed to pass this test.

The first attainment of $M$ occurs after $4M/b$ and by $(b-4)M/b+1$. For the latter claim remove $4M/b$ in position until the hit. This gives coefficient $a+m+4$ and a positive entry at least $M/b$. There is no loss of sign by the ordinary lower estimate, including for the translated path. A bounded miss at the simple target $(b-4)M/b$ is repaired in one step. For the earlier exclusion use the unit mass bound of [WeightedBridge, (4)](../rivers/WeightedBridge.md) on this orbit with the same weight $r$. The initial allowance and time would require
$$
                   1-r^b\le 1-r^6+r^{-2}(1-r^4),
$$
which is false. In this use $L_r r^{g-c}<1$ and $a+m-c\le2$.

On nonnegative excesses above $M$ subtract $4M/b$ also in time. The resulting coefficient $a+m+1-4$ is below $c$, hence the peak of the excess is $O_b(h)$ by ExactFloor. A fall below $M$ has deficit at most $Dh+O_b(1)$ and the reverse coefficient is $-a-m$, so (5) applies in the last $M/b$ clocks. Removing $M$ in position and $M-M/b$ in time gives exactly the signed comparison of Section 2. We have proved that at time $M$ all the launches of the same parameter agree with height $M+O_b(h)$, with no prior negative output or attainment of $2M$.

## 4. One successful start for each prefix

Fix **any** $V=b^n\ge bM$. Put $Y'=mV$. At coefficient $a$ there exists an ordinary successful start at clock one or two of the given parameter with height $Y'+v$, where $v$ lies in (2). Here we use success at the first **unit** coefficient. We can make this choice independently for every power $V$.

For a miss tag use the entire clock-one tail from UnitWeights. For a positive lead $(\tau,w_0)$ use the signed permutation of [SupportedRecords](SupportedRecords.md) at an order $N'$ with $X=DN'$ within a fixed distance of $Y'+5.5M/b$. As in [ShortRelease, Section 1](../rivers/ShortRelease.md), the first deficit after the hit is $X-2-a-F(w_0)-s(\tau-1)$. Prescribe a sufficiently long fixed suffix of maximal digits there, possible since $D$ is coprime to $b$. All subsequent deficits to the deadline are $X+O_b(h)$, since they involve a bounded number of digit sums, and each integer differs from $Y'$ by about $5.5M/b$, strictly between zero and $V$. Thus each digit sum is $m+O_b(h)$, uniformly even for very large $n$. The position at clock one is negative of size at most $O_b(h)$. Indeed its negative contains the sum of the digit sums including the prescribed one, plus a fixed constant. Clock two therefore supplies $X+O_b(h)$, as required.

This clock-two launch is ordinary until the next stabilized record. Protect it through $K N'$ clocks by the complemented reverse bound on a power comparable to $K N'$ as in [FastDelay, Section 5](FastDelay.md). Its size is $DN'+o_b(N')$. A sign change later would require a fresh ordinary entry of height at most $DN'+O_b(1)$ after that time to give the next record, impossible for sufficiently large fixed $K$ by [TwoWeights, (3)](TwoWeights.md) at the strictly supported unit line. The actual record then gives success by SupportedRecords. This argument uses no estimate from sampling the starts at $a+m$.

Remove $Y'$ from the successful launch through the observation at $M$. The comparison on its excess is at $a+m$ and remains positive there by Section 3. The prefix adds exactly since the position in excess stays below $2M<V$. Thus at $M$ the successful launch coincides with the original launch plus $Y'$. This proves success at $a$ for the original start with this prefix. The input that proved agreement could vary with $V$, but the original launch at $a+m$ has not changed.

## 5. Positivity for all subsequent clocks

For $m=0$ the claim follows from Section 4 and the uniform lower estimate for successful starts in UnitWeights. Let $m\ge1$. Through the first $b^2M$ clocks the unprefixed launch cannot lose positivity, since its initial height is at least $5M/b$ and its decrease over this range is $o_b(M)$ by AnyStride. For clarity, complement below a larger fixed power multiple of $M$, using the same power for the clock. After any crossing above it a new fall below it starts at deficit $O_b(h)$, so this also covers paths that reach this larger power.

On any range through $bV$ on which positivity is known, the prefix in Section 4 adds exactly until the first attainment of $(b-m)V$. On the successful launch the value at $dV$ is at least $dV-O_b(n^4)$ uniformly by UnitWeights. If the prefix identity has already ended, the unprefixed path remains at least $(b-m)V-O_b(n)$ through $bV$ after that attainment. Indeed any deficit below this pivot enters with size $O_b(n)$ and, below $V$ in deficit, has fixed reverse coefficient $m-(a+m)=-a$ by complementing at $(b-m)V$ and $bV$. Thus (3) holds in either case. In particular the end height is at least $(b-m)V-O_b(n^4)$. It protects the following range through $b^2V$ by the same retention argument from a positive fraction as at the first scale. Induct from $V=bM$ through all powers. $\square$

See [EarlyRelease](../rivers/EarlyRelease.md) for the application and [the checks](../rivers/verify_early_release.py) for the constants, shifts, and recovery of the unprefixed comparison.
