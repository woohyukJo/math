# A failed fast launch would force an interval of failures

Let $b$ be sufficiently large, $D=b-1$, $s=s_b$, $F(x)=x+s(x)$, and let $\mathcal P$ be one orbit under $\sigma^{b^n}$ for all sufficiently large $n$ on a nonzero stable cycle of doubling $\sigma$ modulo $D$. Assume the full period $\ell$ is at least $b^{3/4}$. Write $\ell=Gu$ where $G$ is supported on primes of $b$ and $(u,b)=1$. Then $|\mathcal P|=u$.

Use the first exact speed-$b$ coefficient $g$ of [FastRecords](../comparison/FastRecords.md) on $\mathcal P$. An ordinary launch obeys
$$
             x(t+1)=F(x(t))+g-s(t),\qquad
                        x(t)-t+g-1\equiv 2^t p\bmod D,\quad p\in\mathcal P .
                                                                    \tag{1}
$$
Success means no loss of sign and $x(t)/t\to b$. Call the orbit eligible if the stabilized list at $g$ has at least one miss or at least one hit of positive lead, as in [FullFastIntervals](FullFastIntervals.md). Hits with lead zero are allowed at other tags.

**Theorem (hand proof candidate).** On an eligible orbit, at every phase parameter $p$ **all sufficiently large inputs at clock zero or one are successful**.

The main step reverses the implication in [FastTransfer, Section 2](FastTransfer.md). A single large failed value can be prescribed exactly at clock one after a much larger cut. The new scale can be arbitrarily large relative to the failed value, thanks to a lower bound at speed one. This produces a whole interval of failures. With an interval available we can prescribe the rotation at the next transfer. The assertion covers the individual exceptional inputs left open by density-one arguments.

## 1. Tools at the two speeds

We record three facts used in the proof.

**Positivity.** For sufficiently large $b$, $0.49b\le g\le0.56b$ and $\Lambda>0$ on these labels, by [FastBracket](../comparison/FastBracket.md), FastRecords and [HalfCell, Section 1](HalfCell.md). By [AllDepthThreshold, Section 1](../comparison/AllDepthThreshold.md), the ordinary launch (1) from any clock zero through two with height at least $3b$ is nonnegative forever. Indeed use cost $1-g$, which satisfies the lower condition with a fixed positive margin, and take simple targets above the initial height tending to infinity. The initial count is nonnegative. Any finite prefix before a proposed sign loss is bounded, so a sufficiently large such target excludes the loss. This fact holds even if the launch does not attain speed $b$.

**Stabilization and delay.** Put $P=b^n$, $T=P/b$. At fixed $b$ and sufficiently large $n$ a nonnegative launch from clock one with height at most $(n-1)^{12}$ has a continuing record if it attains $P$ by clock $T$, or misses there with deficit $P-1-x(T)\le(n-1)^5$. Every such launch succeeds at speed $b$ by FastRecords. Also, the first property of Section 1 of that note holds at $g$, the first nonempty stabilized list. With time scale $T$ and position scale $P$, an entry of height $\le H$ at a clock $\ge C_b(1+H)$ has peak at most $\rho_b bP$ through $bT$ on its nonnegative portion, with $\rho_b\to0$ as $b\to\infty$. In particular a successful ordinary launch already present at $bT$ must have value above $bP-P$ there. The latter assertion is the uniform exclusion at a power in FastRecords.

**A successful input in every sufficiently large interval at one tag.** There is a tag $p_*\in\mathcal P$ such that for every sufficiently large $n$ there is a successful launch of parameter $p_*$ in
$$
                 3T\le x(t_0)\le0.01P,\qquad t_0\in\{1,2\}.          \tag{2}
$$
A miss supplies all sufficiently large inputs at clock one. For a hit of positive lead, Section 1 of FastTransfer gives density one there. One can also see (2) without the density theorem. In that section choose $X=DN$ near $0.005P$ with the low digits of $V_0=X-D-2-g-F(w_*)-s(\tau-1)$ all maximal up to a fixed length. Since $(D,b)=1$ this costs a bounded change of $N$. The quantity $W=F(V_{\tau-1})-X+1-g$ is a sum of nonnegative digit sums including $s(V_0)$ plus a fixed constant. We may ensure $W\ge0$. The transfer at spatial order $N$ now supplies a clock-two value $X+g-3-F(W)=X+O_b(\log X)$ with parameter $p_*$. It is positive and ordinary by the first fact above, and has a stabilized record at the next cut of order $N$ by the transfer permutation. Its size is $O_b(N)$ there, so the second fact gives success. This order $N$ need not coincide with the order $n$ specifying the interval.

## 2. Programming an exact value at clock one

We use the larger digit of [ThreeCrossings](ThreeCrossings.md) and the signed agreement of [PositiveWraps, Section 4](PositiveWraps.md). First note the freedom in the intermediate scale. For each sufficiently large real $Y$, there is a regular height $h$ in the sense of FastTransfer with
$$
         h=o(Y),\qquad \log_b Y=o(h),
          \qquad h-1\text{ in (6) of PositiveWraps at a regular height}.
                                                                    \tag{3}
$$
In fact choose a regular $h'$ between $(\log_b Y)/4$ and $(\log_b Y)/3$. This is possible by the upper density $O(1/b)$ of exceptions, for $b$ large. By PositiveWraps, the union of candidates for $h-1$ at $h'$ contains at least $10^{-5}b^{h'}$ integers between $0.75 b^{h'}$ and $0.88 b^{h'}$. The upper density bound applied again gives a regular $h$ among the shifted candidates. Thus one may take $h\asymp b^{h'}$. No upper bound on the number of preceding exceptional heights is needed.

Keep $h$ as above and put
$$
 M=b^h,\quad Q=M/b,\quad H=Dh,\qquad
        0.84 b\le k\le0.85b,\qquad
        0.0083b\le j\le0.0087b,\quad Z=jQ .
$$
Choose any integers $k,j$ in these ranges. Use an integer $X$ satisfying
$$
       0\le X\le0.002Q,\quad X\equiv j-2k\bmod D,\qquad
       L=Z-X,\qquad n=(H+k+kM-L)/D .                               \tag{4}
$$
For a prescribed phase $\pi\in\mathcal P$ at the cut $T=b^{n-1}$ take the normalized parameter $p=\sigma^{-T}\pi$. There are inputs of this progression throughout (2) for large $n$. The following is the translation identity of FastTransfer, Sections 2–3, at the enlarged range (4). Every launch $y$ in (2) of this parameter stays positive to clock $T$, with $y(T)<P$ after an earlier attainment of $P$, never reaches $2P$ through $T$, and satisfies
$$
            y(T+1)=P+X+c_\pi,\quad |c_\pi|=O_b(h),\qquad
            X+c_\pi+g-2\equiv2\pi\bmod D .                         \tag{5}
$$
The integer $c_\pi$ is the same for the entire range of $X$.

Here we check the extension down to zero, since only (6) of FastTransfer with $X$ of order $Q$ was used there. The sign and width of $L/M$ in (3) there still hold. In the last block the reset is at $L+O_b(h)=Z-X+O_b(h)$. If it is already above $Z$, the initial excess is $O_b(h)$, which fits the same subcritical estimate. Otherwise the input is at least $Z-0.002Q-O_b(h)$ and the proof with the pivot $Z-\lfloor0.04b\rfloor Q/b$ still forces attainment of $Z$ before the last $Q$ clocks. The remaining prefix removals give the signed comparison of order $h-1$ at coefficient $g+1-k+j<a_0$. Its endpoint for the given cut phase is independent of $X$, since the last signed starting position has magnitude $O_b(h)$ and the power shift preserves the orbit. Explicitly $W_\pi=Z+O_b(h)$ and $c_\pi=F(W_\pi)-Z+g$. The congruence in (5) also follows directly at clock $T+1$ since $P\equiv T\bmod D$. These verifications use only the coordinate and agreement computations in FastTransfer. They do not use its sets of successful phases.

Now fix a large integer $v$ permitted at clock one, of parameter $\pi$, so $v+g-2\equiv 2\pi\bmod D$. Choose (3) with $Y=v$. Determine $c_\pi$ using any sample in (4). We can set
$$
                                 X=v-c_\pi                          \tag{6}
$$
because $h=o(v)$ and $v=o(Q)$. The congruence in (5) guarantees the residue required by (4), and changing $X$ changes $n$ and $p$ as prescribed. For this $n$ all launches in (2) of parameter $p$ have the specified position $P+v$ at clock $T+1$. We have $v\le(n-1)^{12}$ with room to spare.

## 3. The reverse implication

Suppose that $v$ in (6) is **unsuccessful**. Let $x$ be its ordinary trajectory at clock one. It remains nonnegative by Section 1. It cannot have a record at $(T,P)$, as such a record would imply success. In particular
$$
                      x(i)<P\quad(1\le i\le T),\qquad
                   x(T)<P-1-(n-1)^5 .
$$
We claim that *every* $y$ in the specified part of (2) is unsuccessful. By exact addition of prefixes,
$$
                       y(T+i)=P+x(i)\qquad(1\le i\le T).
$$
Indeed (5) starts the identity and on all inputs the prefix is one in both coordinates, with $s(P+x(i))=1+s(x(i))$ and $s(T+i)=1+s(i)$. This is where positivity of the smaller trajectory is essential. Its clock may be much larger than $v$.

Thus at $2T$ the gap of $y$ below $2P$ is greater than $(n-1)^5$. Until $bT$, every crossing above $2P$ has height at most $D(n+1)+O_b(1)$ above this level and delay $\gg_b n^4$ from $2T$. This follows from the one-step bound below $2P$. Remove $2P$ and $2T$ on any nonnegative portion of the excess, until a proposed first hit of $bP$. The coefficient is still $g$, both prefixes add on the actual inputs and the phase parameter rotates by $2^{2T}$ on the same orbit. The delayed estimate of Section 1 bounds the excess by $\rho_b bP$. Thus a hit is impossible. A successful $y$ would have to satisfy
$$
                        bP-P<y(bT)\le 2P+\rho_b bP ,
$$
a contradiction. A sign loss of $y$ itself would already be failure. This proves the claim uniformly over all the choices in (2).

## 4. Prescribing the rotations

If there were arbitrarily large unsuccessful inputs at clock one on any remaining phase, (6) and Section 3 would give arbitrarily large orders $m$ with a parameter $p_0$ for which **all** launches in
$$
                   3b^{m-1}\le x(t_0)\le0.01 b^m,\qquad
                               t_0=1,2                             \tag{7}
$$
of parameter $p_0$ fail. The phase at this first new order can depend on the input.

Apply (3)–(5) again, now with $Y=b^m$ and cut phase $\pi=p_0$. In place of (6), take **all** $X$ of the required residue in
$$
                          0.004 b^m\le X\le0.006 b^m .
$$
These fit (4) since $b^m=o(Q)$. As $c_\pi=O_b(h)=o(b^m)$, the values $X+c_\pi$ are in (7), of the correct phase at clock one. Thus all fail. By Section 3 we get the same assertion as (7) at each new order $n$ with parameter $\sigma^{-b^{n-1}}p_0$. The values of $n$ are **consecutive integers** by (4). The length of their interval tends to infinity and they all exceed $m$.

If $u>1$, choose $n$ with $b^{n-1}\equiv1\bmod u$. For $u=1$ take any of them. Also $G\mid b^{n-1}$ at every sufficiently large choice. The rotation $\sigma^{-b^{n-1}}$ is therefore the same at every selected step on $\mathcal P$, of order $u$, by the Chinese remainder theorem. Iterate at most $u$ times, always starting with a sufficiently large order at the fixed base. The parameter must visit $p_*$. This contradicts the existence of the successful launch in (2) there. It rules out arbitrarily large failures at clock one. A sufficiently large clock-zero input maps to a large clock-one input of the same parameter, so the theorem follows. $\square$

This proof uses only the larger digit in ThreeCrossings. In particular it does not require a uniform bound for the number of components of any fast graph, or an assertion about the typicality of an individual failed input. The [checks](verify_reverse_fast.py) test both changes of time, the exact integer chosen in (6), the extension to all the later powers and the rotation. The application is [AllLargeBases](AllLargeBases.md).
