# Where an actual river must repeat a row

Fix $b\ge2$, $D=b-1=2^\alpha m$, $s=s_b$, $F(x)=x+s(x)$. On a physical doubling label use the stable residues modulo $D$, i.e. the multiples of $2^\alpha$ above the label modulo $m$. In this note $\mu_b$ is the uniform measure on the **negatives** of these stable residues divided by $D$, and $\Lambda_b=\Lambda(\mu_b)$ as in [RotationIteration](../comparison/RotationIteration.md).

Fix $\epsilon>0$. For every sufficiently large $b$, choose any label and cost $-b\le\delta\le b$. For $h$ sufficiently large at this fixed base put
$$
 P=b^h,\qquad d=P-Dh-1+\delta.
$$
Follow the ordinary river $X'=F(X)+d$ from any
$$
 0\le X_0\le P+Dh,\qquad X_0+d\text{ on the indicated stable label}.
$$
Use starting row **one** for this whole interval. The assignment of rows is specified in Section 1. During rows $1,\dots,bP$ there are no skipped rows. Divide them into $b$ groups
$$
 qP+1,\ldots,(q+1)P,\qquad q=0,\ldots,D .
$$
Then the following hold.

* Every group with $(\delta+q)/b\le\Lambda_b-\epsilon$ contains at least one repeated row.
* The whole final segment with $(\delta+q)/b\ge\Lambda_b+\epsilon$ contains **at most one** repetition in total. It contains none if the first row of that segment is entered with signed offset $O_b(h)$.

For example, if the first $l$ groups are in the first range, the first visit to assigned row $lP+1$ takes at least $lP+l$ ordinary steps. The two criteria leave at most $2\epsilon b+1$ intermediate groups. These are tests for the **presence** of repetitions. There can be more than one repetition in a group in the first range. We do not obtain the time difference modulo the period needed to identify different phases.

## 1. Signed offsets

Write $X=iP+y$, $-P\le y<P$. For a step try row $i+1$ and denote the resulting offset by $y'$. If $y'<-P$ keep row $i$ with offset $P+y'$ (a repetition). If $y'\ge P$ use row $i+2$ (a skip). Otherwise use $i+1$. The one-step bound and $d=P+O_b(h)$ ensure these rules fit in the indicated rows for large $h$. More explicitly the formulas at $w=-1-y$ are
$$
 \begin{aligned}
 y'&=F(y)+s(i)-Dh-1+\delta &&(0\le y<P),\\
 w'&=F(w)+1-\delta-s(i-1) &&(-P\le y<0).
 \end{aligned} \tag{1}
$$
The latter gives the tentative $w'=-1-y'$. A repetition is $w'\ge P$, and the new depth is then $w'-P=O_b(h)$. Every change of sign gives magnitude at most $Dh+O_b(1)$ for entry to the negative side, and at most $D(h+1)+O_b(1)$ for entry to the nonnegative side. Each actual step is strictly positive and eventually exceeds $P/2$, so the path cannot remain indefinitely in a single row.

Every nonnegative portion starts at most at $Dh+O_b(1)$, including any initial nonnegative offset. As long as it continues, the first rule uses a decreasing clock after complementing $i$ in $b^2P$,
$$
 y'=F(y)+2D-1+\delta-s(b^2P-1-i).
$$
The [reverse bound](../comparison/AnyStride.md) keeps $y\le Dh+o_b(h)$ on all such portions, so no skip can occur. This argument applies up to a putative first skip. The second formula in (1) is used only when $i\ge1$. At an input in group $q$, with $j=i-1-qP$, its phase is
$$
 w-j-(\delta+q)\equiv-(X+d)\pmod D . \tag{2}
$$
A repetition changes the assigned row relative to the tentative rule, but (2) still holds at the next actual input by its definition.

## 2. Compulsory repetitions, including very small depths

Suppose the first criterion holds and that a group has not yet had a repetition. If its initial signed offset is nonnegative, then at $i=qP+1$ the digit cost $s(i)$ is bounded in terms of the base. The first surviving nonnegative output is $o_b(h)$ by Section 1, and the next is negative with depth $Dh-o_b(h)$. Thus within at most two steps we have a negative input unless there has already been a repetition.

Starting at local clock $0\le j\le2$, this gives the equation with cost $A=\delta+q$,
$$
 w'=F(w)+1-A-s(j),\qquad w=j+A+d_j+Dn,\qquad 0\le d_j<D ,
$$
where the $d_j$ follow the comparison cycle in (2). If $n\ge0$, [AllDepthThreshold](../comparison/AllDepthThreshold.md) applies with target $P$ and gives the desired repetition.

If $n<0$, we have $w<j+A$ and $A\le b/2$ by $\Lambda_b\le1/2$. Until the first negative output, as long as the clock and depth are single digits, the exact equation from this position gives
$$
 w_{j+t}=j+t+A+2^t(w-j-A).
$$
A negative output therefore occurs in at most $\lceil\log_2(2b)\rceil$ steps. Before then the formula stays below $b$, proving the single-digit condition, and the overshoot is $O(b)$. Thus the actual signed offset is now nonnegative and $O(b)$. One further ordinary step gives negative depth $Dh+O_b(1)$, now with nonnegative count for large $h$. Its local clock is at most $\sqrt b$ for sufficiently large $b$. The growing conclusion of AllDepthThreshold again forces a hit by clock $P$. This treats an initial depth of zero as well as a depth almost as large as $P$.

## 3. At most one late repetition

Suppose the final segment in the second criterion starts at group $q_0$. On the entire segment write $j=i-1-q_0P$. Until its end $s(i-1)=q_0+s(j)$, since the quotient of $j$ by $P$ is at most $D-q_0$. Each uninterrupted negative portion therefore has exactly the same cost $\delta+q_0$ and the correct cycle. Every such portion from a fresh depth $O_b(h)$ stays below $P$ by the bounded side of AllDepthThreshold, taking its floor exponent of order $\log_b h$. A switch of signs merely gives a new small entry. If the first depth is arbitrary, its first repetition supplies a fresh small entry as well, proving the assertion. $\square$

For a sequence of comparison cycles tending to uniform phases one can use the two numerical cutoffs for the **all-depth** threshold in [UniformRotation, Section 5](../comparison/UniformRotation.md). The proof does not specialize the base. Its fixed $h$ threshold for a given base need not be effective.

The [integer examples](verify_sparse_threshold.py) check the signed update, the restart identity and the propagation of the phase. The unbounded comparison is the hand proof in AllDepthThreshold.
