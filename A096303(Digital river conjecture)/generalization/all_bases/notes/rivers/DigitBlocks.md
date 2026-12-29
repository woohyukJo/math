# Reusing intervals of a two-digit comparison

**Status.** A hand bound on the complexity of verifying one proposed [PhaseCover](PhaseCover.md) certificate. We give a complete table construction for the complexity bound and a simpler method for direct timing. The [table tests](verify_dyadic_blocks.py) check selected slices. The [timing program](digit_blocks.c) stores one reusable entry per clock segment and phase. It is run by [verify_digit_blocks.py](verify_digit_blocks.py).

Use $b\ge128$, $D=b-1$, $B=b^2$, the digits $s=s_b$, the phase cycle $d$ of length $\ell$, the closure count $N$ and the terminal multiplier $m$ of PhaseCover. Only the cost of the three integer comparisons is considered here. The cost of choosing parameters, certifying the fast coefficient and resolving failures is separate.

## 1. Reuse with no digit wrap

Let $S(x)=s(x\bmod B)+\lfloor x/B\rfloor$ on signed integers. In particular $S(x)=s(x)$ for $0\le x<b^3$. In an interval of clocks having constant upper digits above the two low ones, consider two runs of the same update at the same coefficient. Their initial height and clock are related by
$$
          \bar x=x+b\xi+\alpha,\qquad \bar t=t+b(\xi+\alpha).
                                                                    \tag{1}
$$
The two clock lists advance in the same direction, either both increasing or both decreasing. In this section $t$ denotes the actual argument of $s(t)$ in the update, so it is the decreasing clock for the last test of PhaseCover. The two lists start at the same low clock digit and the same phase. Assume the clock changes in (1) do not alter the digits at $B$ or above throughout the segment. Assume also that adding $\alpha$ to the units digit of the first height and $\xi$ to its next digit stays in $[0,D]$ at every input. On signed heights use the digits of $x\bmod B$.

**Lemma.** The displacement over the entire segment is the same in the two runs provided clipping makes the same adjustments and all required bounds hold.

Indeed $S(\bar x)-S(x)=\alpha+\xi=s(\bar t)-s(t)$ at every update. Thus the height difference in (1) persists by induction, including the prescribed clipping adjustments. For the reverse comparison the height used here is the original deficit. The extra stop conditions are enforced step by step on every reused segment.

The relation (1) can be tested without choosing shifts in advance. With $q=\lfloor t/b\rfloor$ put
$$
          n_*=\lfloor(t-x)/D\rfloor,\qquad z_*=q-n_* .
$$
At fixed phase and price, the difference of $t-x$ between the two runs is a multiple of $D$. Thus $\alpha=\bar n_*-n_*$ and $\xi=\bar z_*-z_*$ give exactly (1). These statements hold for both phase conventions of PhaseCover, including the sign on the reverse deficit. Eligibility is the intersection of three intervals.

* The extrema of the two input digits give intervals for $\alpha$ and $\xi$.
* For every absolute constraint on input or output, use the corresponding interval for $b\xi+\alpha$. A lower restart to floor $H$ takes a whole number of steps of size $D$ in height. If clipping raised the input to $v$, impose $H-D<v+b\xi+\alpha\le H$. If it did not, impose only the lower inequality. For clipping down to the ceiling $B-1$, enforce the upper inequality with that ceiling, adding the strict lower one if a reduction was made. The same multiple of $D$ is then used in the two runs. Exclude any negative reverse output from the reusable segments. The block containing a stop is evaluated directly.
* On the forward test the quantity $x-t$ changes by $-D\alpha$. Its lower bound therefore shortens the interval for $\alpha$.

The implementation evaluates the forward first 22 rows and the suffix with special closing tests directly. It also evaluates the initial rows through the change of lower floor directly. Each remaining segment is contained in a single row of $b$ clocks. In a row sweep we store the last such three intervals, the displacement and the upper clock digits for each incoming phase and position in the row. A successful lookup pays only for one interval test and the addition of the displacement. No hypothesis is made on the fraction of successful lookups.

## 2. A complete table construction

**Theorem.** For given coefficients, closing count, storage budgets, terminal multiplier and phase lists of PhaseCover, the three comparisons on the lists can be decided in
$$
               O\big((1+m)\ell b^{3/2}\log b\big)                  \tag{2}
$$
word operations, where a word holds $O(\log b)$ bits. The cost of testing that the lists cover the phase circle is at most $O(\ell b^2)$ by a naive enumeration. A scan of circular intervals as given below keeps this test within (2) as well. With fixed $m$ the direct separate evaluation on all phases can use $O(\ell b^2)$ updates. The complexity bound is for replay of one candidate, regardless of success. It does not assert that suitable prices or short covers exist.

For the coverage calculation, translate a Boolean list of the selected samples by $jb\bmod\ell$ for each $0\le j\le K$. For the lower direction each occupied index $p$ now covers a circular interval from $p$ to $p+K-j$. For the upper direction reverse signs in both shifts. Add one at the interval start and subtract one just after its end, splitting at the cut at zero. If its length is at least $\ell$ the whole circle is covered. Summing these differences costs $O((1+K)\ell)$ per list. This suffices to check any supplied list.

### 2.1. One update in two coordinates

For increasing clock $t=qb+u$ with $0\le u<b$, let $a$ be the current coefficient in the selected comparison. Its phase condition is $x-t+a-1\equiv d\bmod D$. Write
$$
       x=qb+1+u-a+d-Dn,\qquad z=q-n,\qquad \theta=u+1-a+d .
$$
The count $n$ now uses the exact phase and coefficient. The chart will allow a signed value of $q$. For a step from this input set
$$
   r=\left\lfloor\frac{n+\theta}{b}\right\rfloor,\qquad
   \epsilon=\lfloor 2d/D\rfloor,\qquad
   n'=n-\epsilon+r+\left\lfloor\frac{z+r}{b}\right\rfloor .           \tag{3}
$$
In the physical clock row this is exactly $x'=x+S(x)+a-q-u$. In fact $\lfloor x/b\rfloor=z+r$, and $S(x)=x-D(\lfloor x/b\rfloor+\lfloor x/B\rfloor)$. Use $d'=2d-D\epsilon$ in the new height formula, allowing $u'=b$ at a row endpoint.

The reverse comparison also has (3) as its update. Here put $t$ equal to the number of reverse steps already made, set $p=\lfloor t/B\rfloor$, and write $i=t-pB=qb+u$. The actual decreasing clock is $mB-1-t$. Replace the deficit $w$ by $x=-1-w$. Since
$$
  S(-1-w)=2D-1-S(w),\qquad
  s(mB-1-t)=m-p-1+2D-q-u ,
$$
the new coefficient is $a=C-K_++m-p$. The corresponding phase satisfies $x-i+a-1\equiv d\bmod D$, by the congruence on the deficit. Thus (3) applies until the first $x'\ge0$, when the stopping test (7) of PhaseCover must be made. At each change of $p$ just recompute the count from the height and the new coefficient.

### 2.2. Normalization and row partitions

Set $S_0=\lfloor\sqrt b\rfloor$. Partition each row into consecutive pieces of at most $S_0$ steps. Each application to a piece starts in one of a fixed number of charts. For any integer $j$, replacing
$$
            x\ \mapsto\ x-jB,\qquad q\ \mapsto\ q-j,\qquad
                         n\ \mapsto\ n+jb
$$
preserves (3) and the phase for a whole piece when the height bounds are translated as well. This follows also from $S(x-jB)=S(x)-j$. No rotation of the phase list is needed for this coordinate change.

In the lower test the raw input is nonnegative. At the first time take its largest allowed representative up to $28D$. A subsequent raw output is at least $25D-D+1-b/2-2D>0$ by the restart. If the piece starts below $B$, retain $j=0$ and the restart rule. If it starts at or above $(b-1)B$, use $j=b-1$ and check that the translated height plus $K_-$ is below $B$ on inputs and outputs. Between these regions use $j=\lfloor x/B\rfloor$ with no boundary test inside the piece. At entry first check the original upper limit. These charts suffice because before a failure an unmodified height changes by less than $4b$ per step and $4b S_0<B/2$. In the low region even after a restart the peak is at most $B+4bS_0$, since $28D<B$. In either other region no restart can be needed within the piece. The lower test row containing the last enlarged restart is evaluated directly.

For the reverse chart, the original bound is $-b^3+K_+\le x\le -1$ on inputs. At $x\ge -B$ keep $j=0$ and check for a nonnegative output. At $x<-(b-1)B$ use $j=-(b-1)$ and check the lower input bound $-B+K_+$ in the translated coordinates. In between use $j=\lfloor x/B\rfloor$ with no boundary test. The same $4b$ step bound holds until the first failure or stop, since $|C-K_+|\le b/3$ and both original digit sums are at most $3D$. The first piece containing a stop or a failed guard can be evaluated directly to decide the exact event order and check the terminal condition. All full reverse rows are consumed at the original clocks, through $mB-K_+ b$ updates if necessary.

The forward test already has $-16B\le x<B$ at allowed inputs. Use $j=0$. Compute the first 22 rows directly. For the remaining rows the upper ceiling is simply $B-1$. Keep the lower lag constraint, and in the final $K_+$ rows also the closing constraint. The output count at the end of the full word is checked separately. The use of the least permissible count at each clipping step suffices here: it is exactly the replay policy in PhaseCover. The construction decides that specified witness test.

Hence at the beginning of every piece the transformed coordinates have $|n|,|z|\le24b$. For the forward test the bound includes a raw output just before clipping, which can differ from the preceding clipped height by less than $4b$. In all other charts use the displayed normalization, $|q|\le2b$, $|a|\le2b$ and $|x|\le B$ after translation. In each chart the phase sequence and the low clock word are determined by the initial phase and the position in the row.

### 2.3. What one table records

Consider a block of $s_0$ consecutive inputs within such a piece. For this paragraph denote its length by $s$. We build the table even on formal inputs
$$
      |n|,|z|\le W_s,\qquad W_s=24b+16(S_0-s).
$$
Let $e$ be the displacement of the count since block entry, initially zero. Inside the block the current count is $n+e$, its complementary coordinate is $z-e$, and the current height is
$$
                     x=bz+n+\theta-De.
$$
A convenient threshold for an absolute ceiling $Q$ is
$$
        T(\theta,Q)=\left\lceil\frac{bz+n+\theta-Q}{D}\right\rceil,
           \qquad x\le Q\quad\Longleftrightarrow\quad e\ge T(\theta,Q).
                                                                    \tag{4}
$$
In a lower restart chart, first replace $e$ by $\min(e,T(\theta,H))$, with $H\in\{25D,28D\}$. This is exactly the largest representative under the greater of the current raw input and $H$. Forward clipping replaces $e$ by $\max(e,T(\theta,B-1))$. The high charts test the translated bounds in Section 2.2 by (4). A lower high-chart violation at the output uses $\theta'=u+2-a+d'$ in (4). In the reverse low chart a stop is $e'<T(\theta',-1)$.

For the forward chart, after clipping, recall from (4) and (5) of PhaseCover that we must check
$$
  D(n+e)\le1-a+d+16B-K_+ b,\qquad
             e+b-z-\mathbf 1_{\{u>0\}}\le N
                        \quad\text{on suffix rows only for the second test}.
                                                                    \tag{5}
$$
The latter equality of coordinates follows from $q=n+z$.

On formal inputs limit each clipping adjustment to the interval $[-8,8]$, and separately limit each increment from (3) to $[-8,8]$. These limits do not affect the actual calculation up to the first event. Indeed the step bound $4b$ and $|d'-d|\le D$ show that the count change in (3) has magnitude at most $(4b+D+1)/D<8$. On a lower restart the previous clipped input was at least $H-D+1$ and the floor cannot increase. Thus the required lift from the next raw input is at most $4b+D$. On the forward side an excess over the previous ceiling is at most $4b$, and the ceiling cannot decrease. The initial upper input is already valid at the ceiling since $N\ge2$. On the formal domain one may also set an event bit if a clipped forward value still exceeds its ceiling. Beyond a failure or stop, the formal calculation continues for the prescribed number of steps. The output records the final $e$ and the Boolean union of all event bits. Only an event-free transition is used without looking inside it.

These conventions give $|e|\le16s$. They also ensure that an input to the second child of lengths $s_1+s_2=s$ lies in the domain of that child because $W_s+16s_1=W_{s_2}$.

### 2.4. Two interval bounds

For the elementary counting argument, a **history** consists of the actual clipping adjustments, the two quotients in (3), and the event bits at every step. The table only stores the final output.

**Fixed $z$.** As the initial $n$ increases, each intermediate $e$ is nondecreasing. This holds initially. In (4) both the threshold and $e$ are nondecreasing, and either minimum or maximum preserves the property. Limiting a change to $[-8,8]$ amounts to taking another minimum and maximum with $e\pm8$. In (3) the raw next displacement is
$$
 e-\epsilon+r+\left\lfloor\frac{z-e+r}{b}\right\rfloor,
                  \qquad r=\left\lfloor\frac{n+e+\theta}{b}\right\rfloor .
$$
This is nondecreasing in $e$ and $r$ separately. Increasing $e$ by one can lower the last floor by at most one. The bounded-increment version is therefore also nondecreasing.

There are $O(s)$ intervals of $n$ with identical history. Indeed, at each step, $r$ and every threshold $T(\theta,Q)$ used are integer-valued monotone functions of $n$ with ranges of bounded length. Use $W_s<26b$, $|e|\le16s$ and $s\le\sqrt b$. The two signs of (5) each change at most once. Partition at the changes of these quantities. There are $O(s)$ changes in all. On each resulting interval, successive displacements and all clip decisions are identical by induction. The other quotient in (3) is determined by $z,e,r$. This proves the assertion even on histories with an event.

**The $z$ axis.** Isolate as singletons all integer $z$ within distance $16s+72$ of a multiple of $b$ or of $b-N$. Use each complementary interval as a single part. There are $O(s)$ parts since $W_s<26b$. Inside a complementary interval, at fixed $n$, the whole history is independent of $z$. To verify this by induction, the second quotient in (3) cannot change within the interval as $|e|\le16s$ and $|r|\le32$. In (4) each $Q/b$ is within 28 of a multiple of $b$, and $|n+\theta|\le30b$. Thus the threshold on such a complementary interval is strictly on one side of the possible displacement range, with more than eight units to spare. The relevant clips are either inactive or saturated at the formal limit and the event decisions cannot change. The last inequality of (5) is constant in truth value away from the indicated neighborhood of $b-N$. This proves the assertion. Only the history has to agree, not the unused numerical value of (4) in a saturated test.

### 2.5. Composition

For each $z$ part keep a sorted list of $n$ intervals and their final outputs, merging adjacent equal outputs. A leaf table is obtained by splitting at the thresholds of the preceding paragraph. For instance one can scan from the left and keep the current ceiling in (4) while the numerator remains at most $D T(\theta,Q)$. Once the clipping is known, retain the current $r$ while its numerator remains at most $br+D$. Stop also at the first boundary of an event test. This is implemented in [verify_dyadic_blocks.py](verify_dyadic_blocks.py).

Build each parent from two children of nearly equal lengths. Use one representative of each parent $z$ part. On a left-child interval with displacement $e_1$, look up the right-child $z$ part containing $z-e_1$. Intersect the current $n$ interval with the right-child intervals translated by $-e_1$. Combine the displacements by addition and the event bits by union. The number of resulting intersections per parent $z$ is $O(s)$ before the final merging. Indeed, on an interval of identical whole history the left output is fixed, so it lies within a single merged left interval. The right input has fixed $z-e_1$ and a translated $n$. Its output is also fixed, so it cannot cross a boundary between different right outputs. Section 2.4 now bounds the number of intersections.

There are $O(s^2)$ records in a length-$s$ table. Binary search for each first intersection and subsequent sequential scans cost $O(s^2\log b)$ at that node. Summing over its balanced subdivision tree has the same bound. No data from a path at another coefficient are used. In particular actual input phases need not be equidistributed.

For at most $h\le\ell$ proposed starts in each of the lists, take a piece size $1\le s\le S_0$. There are $O((1+m)\ell b/s)$ tables to build for all low positions, initial phases, reverse coefficients and charts. The $\ell$ factor pays for arriving at any phase at any row. Replay of the requested starts needs $O((1+m)h b^2/s)$ lookups plus the exceptional rows and at most one final piece per stop or failure. Including the coverage calculation gives a word-operation bound
$$
                  O\big((1+m)(\ell b s+h b^2/s)\log b\big).
$$
Choosing $s=\lfloor\sqrt{h b/\ell}\rfloor$ gives $O((1+m)b^{3/2}\sqrt{h\ell}\log b)$ as $1\le h\le\ell\le b$. In particular $s=S_0$ proves (2). Storage of all final tables costs $O((1+m)\ell b s)$ words. $\square$

## 3. Experiments and limitations

For a small test of the complete construction run the first command. The other two benchmark the simpler reuse lemma of Section 1, with independent PhaseCover replay first. They use 12 workers and 32 inputs per segment, cut at every row boundary.

~~~text
python -B verify_dyadic_blocks.py
python -B verify_digit_blocks.py --jobs 12 --all-phases --recheck
python -B verify_digit_blocks.py --jobs 12 --samples --all-phases --recheck
~~~

The first script requested 256 slices across the eight charts, with 59,050 checks at internal points, interval edges and their neighbors. The other scripts retain exactly the accepted PhaseCover corpus. They compare three builds of the same C loop. One has reuse disabled, one uses it, and the last one runs the ordinary calculation at every purported hit and checks that the output agrees exactly. The last build also verifies the location of every stop. The two active builds produced identical hit and step counts. Every step total also agreed with the independent integer replay.

| Corpus | Mode | Reused input steps | Total input steps | Direct seconds | Reuse seconds |
|---|---|---:|---:|---:|---:|
| 709 band labels | Cover | 556,366,040 | 1,098,935,107 | 0.740 | 0.748 |
| 709 band labels | All phases | 1,127,391,988 | 1,868,845,394 | 1.491 | 1.054 |
| 297 timing labels | Cover | 1,138,152,810 | 1,815,248,543 | 2.280 | 1.468 |
| 297 timing labels | All phases | 5,354,392,314 | 7,042,070,553 | 6.351 | 2.861 |

These are replay times on a single run, excluding compilation, parameter search, the ordered and inverse comparisons and any fallback. Concurrent load and phase ordering affect elapsed time. In the smallest sparse run the additional accounting cost as much as the skipped work. Storing a full table for (2) can cost more memory and time than a direct scan at these sizes. The measurements do not establish a practical crossover for that construction. Neither algorithm by itself supplies certificates on arbitrarily chosen labels.
