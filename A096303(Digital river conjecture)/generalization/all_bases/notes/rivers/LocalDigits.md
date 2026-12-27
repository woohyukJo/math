# Local digit laws uniform in the position and the successive shifts

Let $b\ge2$ be fixed, $D=b-1$, $m$ its odd part, and $s=s_b$. Give each individual step its own prescribed integer shift:
$$
          X_0=X,\qquad X_{i+1}=X_i+s(X_i)+a_i .
$$
The $a_i$ are independent of the sampled input. They may depend on the interval and be of unbounded size. Assume that all sampled paths have nonnegative inputs through the steps in question.

**Theorem.** Take $X$ uniformly on any interval of $L$ consecutive nonnegative integers. Put
$$
 N=\lfloor(\log_b L)/2\rfloor,\qquad
 w=\lfloor(\log_b N)/4\rfloor,\qquad
 n=\lfloor\sqrt{\log w}\rfloor .
$$
For any power $B$ of $b$ with $1\le B\le w^{1/4}$, the joint law of
$$
                  (X_0,\ldots,X_{n-1})\bmod B
$$
has total variation distance $o_A(w^{-A})$ from independent uniform residues for every fixed $A>0$. This is uniform in the interval location and in the shifts. In particular, for a positive multiple $g$ of $m$ and two paths from $X,X+g$ under these same shifts, both nonnegative through clock $n$,
$$
             \Pr(X_n(X)\ne X_n(X+g))\ll_b (1+g)n^{-1/2}.           \tag{1}
$$
The estimate is useful when the gap is small. Thus for a fixed gap divisible by $m$, the proportion of failures tends to zero in **every** long interval, even for a drift moving arbitrarily with the interval.

For a fixed number of steps the qualitative limiting digit law also follows from [CarryAction](CarryAction.md) with all translation coordinates one. Here we give explicit digits and a growing number of steps. The first randomization creates a common change in many digit sums without requiring any congruence between the shifts. A second one changes the digit sum at just one chosen step.

## 1. Two copies of a digit block

A block of length $h$ at position $r$ of a nonnegative integer $z$ means $\lfloor z/b^r\rfloor\bmod b^h$. In adding several terms inside such a block one must include a carry into its low end. We describe the integer identity used below.

Suppose that in two disjoint blocks the integers to be adjusted have, above their first $g_0$ guard digits, fixed additive offsets $p_i$ for $0\le i<k$, identical in the two blocks. The guard digits are chosen so the incoming carries do not change those offsets. The variable word above the guard is denoted by $a$. On changing $a$ to $a+1$, the digit sum for index $i$ increases by
$$
                         1-D\nu_b(a+p_i+1)
$$
provided that this valuation is at most $f$, and the upper word has at least $f+2$ digits. Here $\nu_b$ counts whole factors of $b$, also for composite $b$. No carry out of the block is changed. Use nonnegative representatives for offsets.

Suppose one group $I$ of offsets agrees modulo $b^{f+1}$ and each outside offset differs from that common value modulo $b^{f-1}$, with $f\ge2$. Choose $0\le a_j<b^{f+1}$ by
$$
                  a_j+p_i+1\equiv b^j\bmod b^{f+1}
                            \quad (i\in I,\ j=f-1,f).
$$
Switch the two upper words from $(a_f+1,a_{f-1})$ to $(a_f,a_{f-1}+1)$. They fit even when an addition makes $b^{f+1}$. The total change of digit sums is exactly $D$ on $I$ and zero on its complement: for an outside offset the two valuations are identical and below $f-1$. All other digits of each sum outside these blocks are unaffected, including in the presence of differing lower carries.

## 2. A common smoothing direction

Let $k\le n$, let $V$ have at least $N/3$ independent uniform low digits, independent of any fixed higher part, and take arbitrary integer offsets $c_i$, $i<k$. In this section write
$$
                     S_i=s((V+c_i)\bmod b^t),\qquad t\ge N/3 ,
$$
using only blocks inside both the uniform part and the $t$ digits. We claim
$$
             d_{\rm TV}(\mathcal L(S),\mathcal L(S+D\mathbf1))
                                    \le N^{-1/2+o(1)} .             \tag{2}
$$
If needed, reduce the $c_i$ modulo $b^t$. Take $g_0=\lceil\log_b(4n+4)\rceil$ and $h=g_0+2n^2+4$. Among disjoint blocks of length $h$, some one list of the $k$ offset words occurs at least $N^{1-o(1)}$ times since there are at most $b^{kh}=N^{o(1)}$ lists. Use a guard word for $V$ so that its sum with each offset guard is not $-1\bmod b^{g_0}$. Thus the carry into the upper word is fixed regardless of the carry zero or one entering the block. This gives common offsets $p_i$ there.

Choose an even $f$ in $[2,2n^2]$ such that no nonzero $p_i-p_j$ has valuation $f-1$ or $f$. There are at most $n(n-1)/2$ obstructed choices. The groups of equal offsets modulo $b^{f+1}$ then satisfy the separation in Section 1. Bundle two blocks per group, use the indicated switch for that group, and change all these pairs together. This changes $S$ by $D\mathbf1$. Each of the two full prescribed patterns of a bundle has the same probability, at least $b^{-2nh}=N^{-o(1)}$. A change leaves all outgoing carries fixed. Thus we may reveal which bundles have one of the two patterns, and all other digits. Conditional on the revealed data, $S$ is a fixed vector plus $D\mathbf1$ times a binomial variable with parameters $J,1/2$, where $J$ is the number of such bundles.

The mean of $J$ is at least $N^{1-o(1)}$, and its variance is at most its mean by independence. The distance of a fair binomial variable from its translate by one is $O((J+1)^{-1/2})$ by unimodality and the central binomial bound. Splitting at half the mean proves (2). All estimates are uniform in the offsets. In particular we may add $D d$ to all components with an independent $d$ uniform on $0,\ldots,b^w-1$ at a total cost $N^{-1/4+o(1)}$ by telescoping.

## 3. Reducing an arbitrary interval to a short recursion

Discard incomplete end blocks of length $b^N$ from the given interval at cost $O_b(b^{-N})$. In each complete block write $X=H_0 b^N+u$. The full high quotients $H_i=\lfloor X_i/b^N\rfloor$ can first be fixed on large pieces. In fact conditional on any particular history through index $i-1$ we have
$$
 X_i=u+C_i+R_i,\quad C_i=H_0 b^N+\sum_{j<i}(s(H_j)+a_j),\quad
              0\le R_i=\sum_{j<i}s(X_j\bmod b^N)\le nDN .
$$
Thus there are at most three candidate next quotients at each step. Put $N'=\lfloor N/2\rfloor$ and divide $u$ into complete blocks of $b^{N'}$ consecutive values aligned at multiples of this length. For each possible history and index discard blocks on which $u+C_i+[0,nDN]$ meets a multiple of $b^N$. This costs $O_b(n3^n b^{N'-N})$ in proportion. On any remaining block all actual $H_i$ are fixed by induction, even for shifts much larger than the length of the original interval.

Write $l=\lceil4\log_b N\rceil$, $M=b^l$, $u=u_*+MV+y$, with $u_*$ the fixed block origin and $0\le y<M$. The low $N'-l$ digits of $V$ and all digits of $y$ are independent uniform. Put $C'_i=C_i+u_*$. If we ignore $R_i$ when taking the quotient by $M$, the middle digit sum is
$$
        S_i=s\left(\left(V+\left\lfloor(C'_i+y)/M\right\rfloor\right)
                                           \bmod b^{N-l}\right).
$$
For every $i$ this is correct whenever $C'_i+y+[0,nDN]$ stays in a single $M$-block. Exclude complete aligned $b^w$-blocks of $y$ which could violate this for some $i$. The cost is $O_b(n(nDN+b^w)/M)$. On the other blocks the displayed offsets are fixed. In particular $S$ is independent of the low $w$ digits of $y$ there.

Using (2) we may insert a new uniform $d$ of $w$ digits. Conditional on the high digits of $y$ and the vector $S$ **before** this insertion, the recursion for $r_i=X_i\bmod M$ is now
$$
        r_i=\left(y+P_i+iD d+\sum_{j<i}s(r_j)\right)\bmod M,
                  \qquad P_i=C'_i+\sum_{j<i}S_j .                 \tag{3}
$$
All $P_i$ are fixed integers and $P_0$ is a multiple of $M$. The formula simply evaluates a deterministic function of the smoothed vector. There is no claim about the high parts of an actual path after changing digit sums. All accumulated errors to this point are $o_A(w^{-A})$.

## 4. Changing just the last digit sum

For each $0\le k<n-1$ consider (3) through $r_{k+1}$. We randomize its residue modulo $B$ while preserving those of $r_0,\ldots,r_k$. The switches may be chosen separately for each proof. Choose
$$
 b^{g_0}> 4n(nD+4),\qquad b^{f-1}> 2n^2,\qquad f\ge2
$$
with the least such positive $g_0,f$. Use blocks of length $h=g_0+f+2$ entirely in positions $\lceil w/2\rceil,\ldots,w-1$ of both $y$ and $d$. The earlier digit sums total at most $nDl<b^{\lfloor w/2\rfloor}$. Thus the incoming carry when forming $r_i$ at a block is in $[0,iD+2]$, using $P_i$ reduced modulo $M$. This bound is independent of all switch choices.

Some type of offset words from $P_0,\ldots,P_k$ occurs $w^{1-o(1)}$ times among disjoint blocks since $h=O_b(\log(2n))$ and $b^{nh}=w^{o(1)}$. Prescribe the guard of $d$ to be zero. Prescribe the guard of $y$ so that no carry into the upper part changes for any of the possible incoming carries and any $i\le k$. At most $n(nD+3)$ choices are forbidden. Denote the resulting offsets above the guards by $p_i$.

In the upper word of $d$ prescribe a common $c$ so that
$$
                     p_i+iD c\not\equiv p_k+kD c\bmod b^{f-1}
                                  \quad(0\le i<k).
$$
Indeed for each $i$ the congruence forbids at most $\gcd(k-i,b^{f-1})\le n$ residues for $c$, using $(D,b)=1$. We can now apply Section 1 to two copies of this type with offsets $p_i+iD c$ and singleton group $\{k\}$.

In the actual recursion the change in $s(r_i)$ is zero for $i<k$: induct on $i$, since the previous digit sums in (3) have not changed. At time $k$ the change is exactly $D$. The residues modulo $B$ up to and including this time have not changed. No incoming carry into a later block invalidates the switch, since the guards work for the stated full range and each earlier switched block preserves every outgoing carry at these times. In $r_{k+1}\bmod B$ only the change $D$ survives.

As in Section 2, select pairs of blocks with either of the two prescribed patterns. Each orientation has probability $b^{-4h}$ for a pair. The conditional law of the new residue is a translate of $D$ times the number of positive orientations, modulo $B$. By [LowDigits, Section 1](LowDigits.md) the error relative to uniform is bounded by $B\exp(-cJ/B^2)$ for $J$ selected pairs. Averaging over the binomial count, with mean $w^{1-o(1)}$, gives at most
$$
                         B\exp(-w^{1/2-o(1)}).
$$
Here and in (2) the unselected patterns are fully revealed. The earlier residues are determined by the revealed data, so this compares the joint law through index $k+1$ to its marginal through $k$ times a fresh uniform residue. As $r_0\bmod B$ is uniform, summing these distances proves the theorem. For (1) take $B=b^{\lceil 2\log_b n\rceil}\le w^{1/4}$ eventually. The proof of [LocalMeeting, Section 1](LocalMeeting.md) uses only this low digit law and cancellation of the additive terms for the two inputs at a given step. This proves the assertion for arbitrary common prescribed shifts. $\square$

## 5. An auxiliary concentration bound

Fix $k\ge1$ and an integer $c$. Put $R(X)=X_k-X+c$. For every integer $j\ge1$ and every $m_0\ge1$, the proportion of the sampled inputs for which $R(X)$ lies within $m_0$ of a multiple of $b^j$ is bounded by
$$
     O_{b,k}\left((m_0+\log N)(b^{-j}+b^{-w})\right)
                       +N^{-1/4+o(1)} .                            \tag{4}
$$
Indeed under the representation before (3), keep also the unreduced sum
$$
              R(X)=c+\sum_{i<k}(s(H_i)+a_i+S_i+s(r_i)).
$$
After smoothing it has the form constant plus $kD d+O_{b,k}(\log N)$. For any target residue the linear part has at most $k$ possible residues for $d$ modulo $b^j$. Counting in its $b^w$ consecutive choices proves (4), including all earlier exclusions. For $b^j\le w^{1/4}$ a better bound $O_b((m_0+1)b^{-j})+o_A(w^{-A})$ follows at once from the joint law of $X_k,X$.

The [integer checks](verify_local_digits.py) test both switches including the guards and arbitrary fixed translations. The application to the first exact coefficient is in [LocalLaunches](../comparison/LocalLaunches.md).
