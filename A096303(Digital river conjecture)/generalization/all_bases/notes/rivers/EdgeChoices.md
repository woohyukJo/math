# No rule using a bounded look ahead can locate all changes

Write $b\ge3$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $F(x)=x+s(x)$, $T_e=F+e$. Fix a nonnegative drift $e$. A label is a cycle of doubling of $x+e\bmod m$. A phase modulo $D$ is called stable when $2^\alpha\mid x+e$. Doubling is a permutation of the stable residues modulo $D$, and reduction modulo $m$ identifies these residues bijectively with $\mathbb Z/m\mathbb Z$. After $\alpha$ steps each orbit is stable.

Let $c$ be any invariant coloring, so $c(T_e(x))=c(x)$ on permitted starts. Fix a label on which two permitted starts have different colors. For a stable point $x$ on this label with $b\mid x$, put $y=T_e(x)$. Then $T_e(x+D)=y+2D$. Call the following two inequalities the left and right changes at $x$:
$$
 \mathrm L(x):\ c(y)\ne c(y+D),\qquad
 \mathrm R(x):\ c(y+D)\ne c(y+2D).
$$

**Theorem.** Fix any integer $r\ge1$ and let $M$ be sufficiently large, above the two starts. Write $H=2+e+D\lceil\log_b(M+2)\rceil$. For any fixed $A\ge2$ put $k_0=\lceil A\log_b H\rceil$. There is a constant $C=C(b,r,A)$ and there are stable points $x,x'$ of the given label in $(M,M+H^C)$, both divisible by $b$, such that
$$
 \begin{gathered}
 \mathrm L(x),\qquad \mathrm R(x'),\qquad
 x\equiv x'\pmod{b^{k_0}},\qquad x+e\equiv x'+e\pmod D,\\
 T_e^j(x)-x=T_e^j(x')-x'\qquad(1\le j\le r). \tag{1}
 \end{gathered}
$$
The points may be the same, in which case both inequalities hold there. If they are different, their distance is at least $H^A$. In fact the same conclusion holds if the list of displacements also includes those from $x+u$ and $x'+u$ for every $0\le u\le r$, each measured from its own start.

Thus even given the indicated suffix, the stable phase and the exact displacements over the next $r$ steps, a deterministic choice of one half cannot contain every change. The rule may depend on $M$ and $e$ and need not be computable.

In particular use actual meeting classes as colors. For any rule selecting one of the two halves to test at each admissible $x$ from this information, a counterexample to coalescence forces a tested pair which never meets, for every sufficiently large $M$. Apply (1) to the rule selecting the other half to see this. Equivalently, if all the selected pairs meet on arbitrarily large such intervals, the label is one meeting class. Only one half at one units digit has to be tested. This does not prove that an appropriate selection passes.

## 1. The positive edges

Consider edges $x,x+D$. With $k$ carries in adding the single digit $D$ one has
$$
 T_e(x+D)-T_e(x)=(2-k)D .
$$
The positive cases are $k=0$, exactly when $b\mid x$, and $k=1$. From $x$ the permitted successors in our auxiliary path are the left endpoints of the edges between these two images in increasing order. Thus there are two choices $y,y+D$ if $k=0$, only $y$ if $k=1$, and none otherwise. In all cases the drift is fixed. For an assigned rule choose the indicated half whenever there are two choices. We refer to the resulting path, stopped when no successor exists, as a selected path.

Suppose (1), with the additional observations, fails throughout the interval. Then there is a rule containing every change: for each observation tuple choose left if a left change occurs there and right otherwise. There is no conflict, and the rule can be extended arbitrarily to other inputs.

Given a sufficiently large stable change $w,w+D$, take the progression of spacing $D$ on the unique stable phase which doubles to the phase of $w$. Find consecutive inputs $x,x+D$ with $T_e(x)\le w<T_e(x+D)$ by taking the first image above $w$. This is possible since the first permitted input on the progression is at most $D$ and the images tend to infinity. Also $x\le w$, $x+D\le w+D$. The crossing is positive. If there are two output edges the unselected one has equal colors at its endpoints, provided $x$ lies in the test interval. Consequently $x,x+D$ is a change itself, and $w$ is its selected successor. This conclusion also holds for a single output edge. In either case $x<w$.

In Section 4 we will place a segment in the test interval which no selected path can traverse. Backward iteration of this crossing argument will give a contradiction.

## 2. A finite shrinking operation

Work at a local drift $d$. Regard the endpoints of finitely many possible edges on one progression of spacing $D$ as contained in
$$
 u,u+D,\ldots,u+nD,\qquad n\ge1 .
$$
Their positive successors have both endpoints in the interval from the minimum to the maximum of the images of these vertices. All images agree modulo $D$. Include every vertex in the displayed interval in taking these extrema.

There is a prescribed suffix of $u$ for which the diameter of these images is at most $(n-1)D$. It suffices to give one placement and a power of $b$ above the entire placed interval. Translation by that power adds a common contribution to the images.

* For $n=1$ take $u=b^2-D$, which gives two carries.
* For $n=2$ take $u=b^2-2D$. The first edge gives one carry and the second gives two. We use $b\ge3$ here.
* For $n\ge3$ set $a=\lfloor n/2\rfloor$, $k=n-a$, $p=2k-1$, $B=b^p$, and $u=B-1-aD$. Both sides of the interval have length less than $B$. Relative to $F(B)$ the images are
$$
 pD-2-jD-s(jD)\quad(0\le j\le a),\qquad
 jD-1+s(jD-1)\quad(1\le j\le k).
$$
The upper bound for both is $(2k-1)D-2$, since $s(jD-1)\le(k-1)D-1$ for $1\le j\le k$ (at $j\ge2$ subtract at least $D$ from $jD-1$). When $a\ge2$, $s(jD)\le(a-1)D$ for $0\le j\le a$. The first group then has lower bound $(2k-2a)D-2$. If $a=1$, its lower bound is $D-2$. The second group is at least $D-1$. These bounds give diameter at most $(n-1)D$, for either parity.

As an application, fix $R$ and let $z_i=T_d^i(z_0)$ be a reference trajectory. Suppose at a specified time all possible edges are contained in the progression $z_i+[-R,R]D$, meaning vertices $z_i+jD$ for $|j|\le R$. A fixed finite word of low residues of the reference, starting at this time, rules out all continuations of positive edges. Indeed the reference is a vertex. At each step prescribe its residue to give the placement just constructed for the lower extreme of the bounding interval. Use the full interval of images for the next bound. Its endpoints relative to the new reference are known exactly, since the common high digits and the drift cancel. It contains that reference even when the reference is not an endpoint of an actual edge. After at most $2R$ steps the diameter is zero. The powers for the finitely many tests can be raised to a common power. This argument does not require knowing any choices of half.

## 3. Killing a bounded number of possible entrances

**Lemma.** Given $b$ and $R$, there exist $L,N$ and $\eta>0$ such that for any list of at most $R$ possible starting left endpoints, a proportion at least $\eta$ of the drifts in any progression of $L$ nonnegative drifts of difference $D$ kill every positive path from all listed starts within $N$ steps. No choice rule is needed here. Killing means there is no such path of $N$ successive edges of the auxiliary dynamics.

**Proof.** Pad a nonempty list to $R$ by repetition. Let $z_{a,i}$ be the ordinary trajectory at the sampled drift from listed start $a$. At time one the possible edges from start $a$ have vertices among $z_{a,1}+jD$, $j=0,1,2$. We will successively rule out the continuations from each start. All constants below may grow with the fixed number $R$.

Suppose the first $a-1$ starts have been treated, the last input clock used being $h$ (initially $h=0$). We have an event specified by finitely many low digits of the references through clock $h$, with probability at least a fixed $\theta>0$ for all sufficiently long progressions. On this event the first $a-1$ starts cannot continue to $h+1$. Initially the event is unrestricted.

For start $a$ we need a fixed bound on the possible deviations at clock $h+1$. If $h\ge1$, choose $B=b^k$ very large compared to $h$ and $1/\theta$. Require each $z_{a,i}$ for $1\le i\le h$ to be farther than
$$
 R_0=2D+h(Dk+D)
$$
from the two ends of its $B$-block. This loses less than $\theta/2$ for all sufficiently long progressions by the individual uniform marginals in [JointDigits](JointDigits.md) and $h(2R_0+2)/B\to0$. No conditional estimate is being assumed. These requirements involve only the prefixes through clock $h$.

At each of these steps the possible vertices are within $R_0$ of the reference and in its residue modulo $D$. Indeed they start within $2D$. In a common $B$-block the digit sums differ by at most $Dk$, and the new vertices lie between the extreme images. This proves the bound through the output at $h+1$ by induction. For $h=0$ the initial bound $2D$ already applies.

Now use the word of Section 2 on reference $a$ starting at $h+1$, with radius $\lceil R_0/D\rceil$ in progression units (use radius 2 when $h=0$). It rules out all continuations from this start. By [JointDigits, (1)](JointDigits.md) the specified word occurs together with the preceding event with probability bounded below by a positive constant, uniformly over the starts. Take a common sufficiently large suffix modulus for the observations and this word. Only the preceding event needs observations from other references. This proves the induction with the last input of this word as the new $h$. There are finitely many stages, so we can fix one sufficiently large $L$, a final $N=h+1$ and a common positive lower fraction $\eta$. $\square$

## 4. Realizing the tests despite look ahead

A selected path may use future information at the previous boundary. We keep a bounded list of possible entrances for the next test, while postponing the actual choice until the next drift is fixed.

Let $R=2^{3r+10}$ and use Section 3 with this $R$. Put
$$
 t=\lceil 3\eta^{-1}\log(8H)\rceil,\quad
 k_{\max}=k_0+Lt,\qquad K=k_{\max}+4D(k_{\max}+Lt+1)+6 .
$$
Take $M_1=M+10H$ and let $A_0=U b^K$ be the first multiple of $b^K$ strictly above $M_1$. Set $E=e+s(U)$ and
$$
 d_0=E+4D(k_{\max}+Lt+1).
$$
Use $t$ tests with $1\le\tau_i\le L$ and, as in [IndividualWords](IndividualWords.md),
$$
 k_i=k_{i-1}+\tau_i,\qquad d_i=d_{i-1}+1-D\tau_i .
$$
Every local drift is at least $3Dk_{\max}$ and $d_i+Dk_i+D\le2H$ for large $H$. Indeed $E\le H+O_b(1)$ and the added parameters are $O_{b,r,A}(\log H)$. As in that note the backward repunit construction fits all blocks inside $[A_0,A_0+b^K)$. Each block has length $b^{k_i}\ge H^2$. Every selected step in a block has size between $d_i$ and $d_i+Dk_i+D\le 2d_i$.

For a fixed parameter sequence the observation tuple at a point of a block can be evaluated from the local coordinates and the current and next block parameters. In fact the left boundary is divisible by $b^{k_0}$, and its residue plus $e$ modulo $D$ is $d_i\bmod D$. The relative trajectories of length at most $r$ from offsets $0,\ldots,r$ ahead of the point are obtained by ordinary iteration. They do not need even the next block except within the last
$$
 (2r+2)d_i
$$
positions of the current block. They never need more than one further block. In particular no absolute high prefix needs to be known to compute the rule. The rule is an arbitrary fixed function on the observation tuples, with arbitrary extensions on missing tuples.

Begin with all possible offsets $0\le v<2H$ in block zero. For each current start compute the selected path until death or until it reaches the last $(2r+2)d_i$ positions of the current block. Earlier decisions are already determined. In this last part consider all positive continuations to the next boundary. Each takes at most $2r+3$ more steps, by the lower step bound. Thus at most $R$ possible entrances into the next block have to be considered for this start. They are computed using the current block alone, without evaluating the choice rule there in the uncertain part. Every entrance offset is less than $2H$.

By Section 3, whatever this list, a fraction at least $\eta$ of the next parameter choices kill **all** its possibilities. The first $N$ steps from any entrance fit in the next block for large $H$. Averaging over the starts, choose one next parameter killing at least that fraction of all current starts with nonempty lists. With this parameter fixed, resolve the postponed decisions at the preceding boundary. Each surviving start gives at most **one** actual new start. Thus there is no factor $R$ in the count after the test. After $t$ choices the number of surviving original starts is at most $2H(1-\eta)^t<1$. A promised death in the last block happens before any further boundary is relevant.

## 5. Completing the obstruction

Let $Y_0$ be the actual beginning of block zero and $Y_*$ the last endpoint in Section 4. Choose $C$ so large that $Y_*+10(D+1)H<M+H^C$. On this larger interval, all ordinary steps from points below its endpoint have length at most $H+O_{b,r,A}(\log H)$, by their digit lengths. This also bounds selected steps by $2H$ for large $H$.

Follow the two differently colored original orbits past $Y_*$ and far enough to have the same stable phase modulo $D$. At most $\alpha+D$ additional steps on each suffice. If necessary enlarge the fixed margin in choosing $C$. The two points have different colors. The list of edges of spacing $D$ between them contains a stable change. Iterate Section 1 backwards until reaching a point below $Y_0$. At each crossing the predecessor lies within $2H$ below the current change, so it is in the test interval and the chosen rule is valid. The sequence read forwards is a selected path passing through all the blocks from some offset below $2H$ at $Y_0$. This contradicts Section 4 and proves (1). $\square$

The argument rules out every fixed amount of look ahead. It does not supply a rule that predicts the changing half in a hypothetical counterexample. The surviving possibilities include arbitrarily delayed decisions and two changes at the same input.

The [integer examples](verify_edge_choices.py) calculate the entire interval in Section 2, enumerate its positive children and search for one drift killing each of several short lists. They do not supply the uniform constants of Section 3.
