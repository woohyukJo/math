# Successful starts on short intervals at the first coefficient

Fix a sufficiently large base $b$, write $D=b-1$, $s=s_b$, $F(x)=x+s(x)$, and take a minimal rotation orbit of a nonzero stable cycle in [FirstUnitCoefficient](FirstUnitCoefficient.md). Let $c$ be its first exact unit coefficient. At a fixed nonnegative clock $i$ and fixed normalized phase $p$ on this orbit, an ordinary nonnegative start $x$ obeys
$$
           x-t+c-1\equiv2^t p\bmod D,\qquad
                     x'=F(x)+c-s(t).
$$
Success means no negative output and asymptotic velocity one.

For intervals $I=[a,a+L)$ of integers with $L\to\infty$ put $M=\log(2+a+L)$. Use either of the following two hypotheses:
$$
 \begin{array}{ll}
 {\rm (i)}& M=o(L),\\
 {\rm (ii)}& M\le L^A\text{ for a fixed }A,\quad
  \displaystyle\max_{x,y\in I+[-CM,CM]} |s(x)-s(y)|=O_C(\log L)
                    \text{ for every fixed }C>0 .
 \end{array}                                                       \tag{1}
$$
Include only nonnegative arguments. These conditions remain valid if the interval is translated by $O(M)$, truncating at zero when necessary in (i). We use (ii) when $M$ can be larger than $L$. A set will be called negligible here if it occupies $o(L)$ positions on every sequence satisfying (1). One can equivalently test (i) and (ii) separately. The same estimates apply relative to any fixed arithmetic progression, by counting in the full interval.

**Theorem.** Unsuccessful starts at each fixed clock and phase are negligible. In particular the proportion tends to zero on **every** sequence of intervals of length growing faster than the logarithm of their upper endpoint. The special signed transfers of [TypicalLaunches, Section 4](TypicalLaunches.md) are also successful outside $o(L)$ orders whenever (1) holds on their interval of arguments $X=D(n+1)$, as detailed in Section 4 below.

Natural density alone would not yield such a statement. For example the consecutive heights constructed in [PowerPlacements](../rivers/PowerPlacements.md) may occupy a vanishing fraction of their initial segment. They satisfy (ii) after multiplication by $D$.

## 1. Local versions of two changes of variable

Take fixed integer shifts and a fixed $q\ge1$:
$$
  V_0=X+a_0,\quad V_{i+1}=F(V_i)+a_{i+1},\quad
  R(X)=V_q-X+u_0,\qquad F_+(z)=z+s(\max(0,z)).
$$
The $a_i$ here are local constants unrelated to a critical threshold. We need the two choices
$$
                  Y(X)=V_q,\qquad Y(X)=X+u_1-F_+(R(X)).             \tag{2}
$$
The exceptional event $R(X)<0$ is negligible. Indeed $R$ is a sum of $q$ nonnegative digit sums plus a constant, and a bounded digit sum in $V_0$ occurs only $o(L)$ times by looking at its first $\lfloor(\log_b L)/2\rfloor$ digits.

**Lemma.** Each $Y$ has the following properties.

* The preimage of any negligible set is negligible.
* On a progression of fixed positive step, suppose the values $Y(X)$ are marked except for a negligible set of inputs. Then the fraction of integers in $I$ farther than $K$ from every marked value tends to zero, taking the upper limit along any sequence (1) and then $K\to\infty$.

Fixed shifts of the variable and omission of $O(1)$ undefined small inputs are harmless. We prove the lemma next. Large upward jumps in $Y$ near a digit carry are allowed. We do not assume uniform integrability of these jumps on an arbitrary short interval.

## 2. Controlling all the local digit changes

As in [LocalDigits](../rivers/LocalDigits.md) put
$$
 N=\lfloor(\log_b L)/2\rfloor,\qquad
 w=\lfloor(\log_b N)/4\rfloor,\quad
               j_*=\lceil20\log_b N\rceil .
$$
Take $X$ uniform on an interval of length $L$, with arbitrary location. For $1\le j\le j_*$ call $X$ exceptional at $j$ if one of the following occurs, using large fixed constants:
$$
 \begin{array}{ll}
 \text{(a)}& V_i\text{ lies within } b^{j/2}+C_1 j
                    \text{ of a multiple of }b^j\quad(0\le i<q),\\
 \text{(b)}& R(X)\text{ lies within } C_1j
                   \text{ of a multiple of }b^j
                         \quad\text{for the second choice in (2).}
 \end{array}
$$
Outside these events, for $|d|\le b^{j/2}$,
$$
                       |Y(X+d)-Y(X)-d|\le C_2j .                   \tag{3}
$$
Indeed no digit at or above position $j$ can change in the updates of $V_i$ before the last output. Each of the $q$ digit sums changes by at most $Dj$. For the second choice, (b) also prevents a sign change or a carry at that position in the last digit sum. Only inputs where the expressions are defined are used.

Let $p_j$ be the exceptional proportion. For each fixed $k\ge0$,
$$
                  \lim_{a'\to\infty}\limsup_{L\to\infty}
                       \sum_{a'\le j\le j_*}j^k p_j=0.             \tag{4}
$$
This is uniform in the location. For (a) split into full blocks of length $b^{2j}$. Once the preceding quotients by $b^{2j}$ are fixed, $V_i$ is the varying low word plus a constant and $O_q(j)$, so there are at most $3^{q+1}$ histories for large $j$. The resulting bound is $O_{b,q}((b^{j/2}+j)b^{-j}+b^{2j}/L)$. This does not require any bound on the sizes of the fixed high parts.

For (b) put $j_0=\lfloor(\log_b w)/4\rfloor$, $j_1=\lceil4\log_b\log N\rceil$. For $j\le j_0$ the joint law in LocalDigits gives $O(jb^{-j})+o_A(w^{-A})$ for every fixed $A$, since $R$ is the difference of the first and last observations plus a constant. For $j_0<j\le j_1$ the same argument modulo $b^{j_0}$ gives $O(jb^{-j_0})+o_A(w^{-A})$. Here $j_1=O_b(\log w)$. Finally for $j_1<j\le j_*$ use (4) of LocalDigits, obtaining
$$
              O_{b,q}((j+\log N)(b^{-j}+b^{-w}))+N^{-1/4+o(1)}.
$$
The weighted sum in this last range tends to zero since $j_*=O_b(\log N)$ and $(\log N)j_1^k b^{-j_1}=o(1)$. This proves (4).

Take small blocks of length $F_0=b^{\lceil 8\log_b N\rceil}$. Apart from $o(L)$ inputs in total, the complete such blocks each contain a point not exceptional at $j_*$. Call them good blocks. Since $F_0<b^{j_*/2}$, (3) based at this one point bounds all differences of $Y(X)-X$ within the block by $2C_2 j_*$. For each fixed progression step $d>0$ we therefore have
$$
 \lim_{K\to\infty}\limsup_{L\to\infty}\frac1L
    \sum_{\substack{X,X+d\text{ in the same good block}\\
                     |Y(X+d)-Y(X)|>K}} |Y(X+d)-Y(X)|=0 .           \tag{5}
$$
Indeed for large $j$ the jump can exceed $d+C_2 j$ only on the exceptional set at $j$. Use the tail sum through $j_*$ and bound the remaining tail by $O(j_* p_{j_*})$. This is (4).

## 3. Multiplicity and image gaps

We give the larger intervals within which the map is close to a translation. On $I$ both formulas in (2) give $Y(X)=X+O(M)$, and the same is true on any enlargement by a fixed multiple of $M$.

In case (i) partition into aligned blocks of length $W$, a power of $b$ with $W\asymp_b\sqrt{LM}$. Ignore the two end blocks and margins of size $C_3 M$ at both ends of every other block. This loses $o(L)$ positions since $M=o(W)$ and $W=o(L)$. On each remaining piece every $V_i$ stays in the same $W$-block as $X$ for sufficiently large $C_3$. Its digit sum equals the fixed digit sum $S$ of the block prefix plus $O_b(\log L)$. Thus
$$
                         Y(X)=X+C'+O(\log L),                       \tag{6}
$$
with $C'=qS$ or $-qS$ respectively, since the last digit sum of $R$ is $O_b(1+\log M)$. Both $Y(X)$ and $X+C'$ remain inside that block.

In case (ii) we need only treat $M$ at least a fixed positive multiple of $L$ by passing to subsequences if necessary. Use one interval with $S=s(a)$ and the same $C'$. On $I$ and all its fixed $O(M)$ translations, the digit-sum oscillation gives (6) directly, since $\log M=O_A(\log L)$ and all the intermediate positions are within the specified buffer. Thus for the preimage use inputs $I$ and for gaps in the target interval use inputs $I-C'$. The latter still satisfy (ii) and have the same digit-sum estimate relative to $S$.

For multiplicities, omit the exceptional sets of (4) for $j\ge a'$ with $a'$ fixed large. Equal outputs of two remaining inputs in these ranges require their distance $|d|$ to be $O(\log L)$ by (6). In case (i) the inputs lie in the same large block. Apply (3) at $j=\max(a',\lceil2\log_b(2+|d|)\rceil)\le j_*$. This gives $|d|\le C_2 j$, bounded solely in terms of $a'$ and the fixed data. Thus a negligible number of target values accounts for $o(L)$ of the retained inputs. Here the entire target range is contained in $I$ in case (i) and a translate of $I$ enlarged by $O(\log L)$ in case (ii), both ranges of type (1). Now use (4) and let $a'$ increase.

For gaps, keep only complete good $F_0$-blocks in the specified pieces. In case (i) the extra cost at their boundaries is $O(L F_0/W)=o(L)$. The exception estimates can be applied on the entire original interval in case (i) and the single translated input interval in case (ii). The translated blocks obtained by adding the corresponding $C'$ are disjoint and cover all but $o(L)$ of $I$. Within each good block, take the outputs on the fixed progression in input order. The intervals joining successive outputs cover its translated block apart from $O(\log L)$ positions at the ends, by (6) at the first and last progression inputs. This loss is negligible since $\log L=o(F_0)$. Monotonicity of the outputs is unnecessary. Intervals of length above $K$ have small total length by (5). Among the others those with an unmarked endpoint cost only $o(L)$ at fixed $K$, by the hypothesis on inputs. Every remaining integer is within $K$ of a marked value. This proves the lemma. $\square$

## 4. Applying the lemma

The successful values at the first coefficient in [RecordLaunches](RecordLaunches.md) have exactly the two forms (2). For a missed tag every sufficiently large input at clock one is already successful, so its next input supplies the first form. For an early tag $(\tau,w_*)$, take $X=Dn$ and
$$
 V_0=X-2-c-F(w_*)-s(\tau-1),
 \quad V\gets F(V)-c-s(j)\quad(j=\tau-2,\ldots,0).
$$
Apply $F$ once more to get $V_\tau$ and put $u_0=1-c$, $u_1=c-3$ in (2). When $R(X)\ge0$ the value $Y(X)$ is the successful input at clock two by [TypicalLaunches, Section 3](TypicalLaunches.md). This uses only its pointwise construction. The excluded sign occurs negligibly by Section 1.

For all but a fraction tending to zero with $K$ in the order of limits of the lemma, any input on the required progression at clock two is within $K$ of a successful input on the same progression. The gaps are multiples of $D$. By (1) of LocalDigits, for each fixed $K$ a negligible exceptional set suffices to ensure agreement at equal clocks with every such nearby start. For this use any fixed number of initial steps first and then let it grow. A sufficiently large input stays nonnegative on each fixed time range, and the finitely many shifts on that range are the same for both starts. A union bound over the fixed gaps followed by the two limits proves negligible failure at clock two. Earlier clocks follow by preimages in (2). At each later fixed clock take one-step images of the already successful inputs, using the image-gap assertion and the same nearby-start argument. This proves the theorem for all fixed clocks.

The signed release in TypicalLaunches, Section 4, gives a finite list of expressions of the second form in (2) in the variable $X=D(n+1)$, after one fixed early hit per tag. Its ordinary portion at $c$ starts at clock two on the correct progression. The preimage lemma now applies to the unsuccessful set there. Thus on intervals of orders whose image interval in $X$ satisfies (1), all the indicated displacements give their canonical deadline value except at a negligible fraction of orders. We count the multiples of $D$ in the full interval of arguments and the order interval is shorter only by a fixed factor. This also gives (7) of [OneGapRecursion](OneGapRecursion.md) locally, simultaneously over any fixed number of neighboring orders. The same preimage argument applies to the marked entries of [NextTables, Section 3](../rivers/NextTables.md). These statements concern the stated prescribed inputs. They do not control arbitrary choices from all high misses.

## 5. The programmed intervals

The intervals of length comparable to $(\log H)^2$ in [NestedPlacements](../rivers/NestedPlacements.md), starting near $H$, satisfy (i), even after multiplication by $D$ and any fixed shift. Here is why the shorter intervals in [PowerPlacements, Section 5](../rivers/PowerPlacements.md) also work. In its notation the interval of orders has length $N_1=b^p$ and
$$
        DH=X-N_1 W-R_*,\qquad X=U_* b^\Lambda,\qquad
       R_*=O_b(N_1),\quad \Lambda\asymp_b W,\qquad
                         \log_b W=O_b(p).
$$
Here $U_*$ is fixed, $W\to\infty$, and $\log H\asymp_b W$. Hence $M$ on the interval of arguments $D(H+i)$ is at most a fixed power of its length. In an enlargement by any fixed multiple of $M$ every argument is $X-v$ with $0<v<b^\Lambda$ and $v\asymp_b N_1W$. The identity
$$
                         s(X-v)=s(U_*-1)+D\Lambda-s(v-1)
$$
shows oscillation $O_b(p)$, verifying (ii). Thus the signed releases and prescribed starts of Section 4 can be made typical on these very intervals. The argument does not show that every orbit enters the programmed table.

The [checks](../rivers/verify_local_digits.py) include the complemented argument, the two changes of variable and the local variation in (3). These are finite checks of identities.
