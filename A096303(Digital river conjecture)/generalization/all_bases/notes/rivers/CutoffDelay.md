# How much later must one allow the meeting?

For $b\ge2$ put $D=b-1=2^\alpha m$, $m$ odd, and let $F(x)=x+s_b(x)$, $T_e(x)=F(x)+e$ with a fixed integer $e\ge0$. Permit $x\ge0$ with $x+e>0$. Let $E_{N,M}(\mathcal R)$ count the classes among starts at most $M$ on a label $\mathcal R$ of $x+e\bmod m$, identifying starts that meet at a position at most $N$. Assume $N\ge M$. This is the two-cutoff question in [Wong's MathOverflow discussion](https://mathoverflow.net/questions/385747/convergence-of-rivers-of-numbers/516539#516539), with a visit exactly at $N$ included. The diagonal $N=M$ is treated in [CutoffMaximum](CutoffMaximum.md).

Use $t=t(M)=\log_b^*M$, where the tower starts at one. Even on a single label, for all large $M$ in **every fixed base** and all integers $0\le w\le t^2$ we have
$$
     \boxed{\quad E_{M+w,M}(\mathcal R)
               \gg_{b,e}\frac{t}{1+(w/t)\log(2+t)} .\quad}          \tag{1}
$$
In particular any allowance of $o(t^2/\log t)$ additional positions still gives a count tending to infinity. At the other end, the following upper bounds are hand consequences of the large-base results.

* For every sufficiently large fixed $b$, at arbitrarily large $M$, an allowance $w=O_b(t^2)$ suffices for at most $\ell=|\mathcal R|$ classes on **every** label simultaneously. The total is then at most $m$.
* With the per-label allowances $r_{\mathcal R}=\ell+\lfloor 5\ell/(2b)\rfloor$ of [TwoExtra](TwoExtra.md), write $W(M)$ for the least $w$ achieving all of them. For $T=\log_b^*X$,
$$
       \frac{T^2}{\log(2+T)}
               \ll_{b,e}\min_{M\ge X} W(M)\ll_{b,e}T^2 .             \tag{2}
$$
Thus $\log(\min_{M\ge X} W(M))/\log T\to2$. We do not have a uniform upper bound $W(M)=O_{b,e}(t(M)^2)$ at every $M$. The intervals of [QuadraticWindows](QuadraticWindows.md) show why that stronger statement would fail.

## 1. Both a small overshoot and a small digit sum are impossible

Let $G(x)=\max_{0\le y\le x}F(y)$. For $x\ge1$ and $G(x)-x\le H$,
$$
            \log_b^*x\le s_b(x)+\log_b^*(H+2)+O_b(1).              \tag{3}
$$
To prove this subtract one largest power at a time. Write $x=B+r$, $B=b^a$, $0\le r<DB$. The preceding input $B-1$ gives $Da\le r+H+1$. On $[B,x]$ the digit sum adds one to that of the suffix, so $G(r)-r\le H-1$. There are exactly $s_b(x)$ subtractions and the same $H$ can be used at every one. If $r+H+2\le Y/2$, then
$$
                          x+H+2\le Y/2+b^{Y/2}\le b^Y/2
$$
for $Y$ large. Start at the zero remainder with a tower of height $\log_b^*(H+2)+O_b(1)$ and restore the units. This proves (3).

Take $q=E_{M+w,M}(\mathcal R)$. We may assume $q<t$ since otherwise (1) holds. Then
$$
                     G(M)+e\le M+w+2m(q+1).                         \tag{4}
$$
If some input $x\le M$ violated this, it would exceed $m(q+1)$ for large $M$ since $F(x)\le2x$. The inequality $F(u+1)\le F(u)+2$ would put the next step of the entire interval $[x-m(q+1),x]$ beyond $M+w$. This includes more than $q$ permitted starts of the label. Each is a different last vertex, a contradiction.

Throughout $[M-t,M+w]$, therefore, $G(x)-x=O_b(t^2)$ by (4) and the same step inequality to the right. Also $\log_b^*x\ge t-1$ eventually. By (3) every such integer has digit sum at least
$$
                             t-O_b(1+\log_b^* t).                    \tag{5}
$$

## 2. A common large digit in each of two blocks

Take the smallest power $B=b^a>2t^2+2t$. The interval in (5) meets at most two consecutive blocks $[uB,(u+1)B)$. Inside each the step length equals
$$
             d_u+s_b(x\bmod B),\qquad d_u=e+s_b(u)\ge t/2,          \tag{6}
$$
by (5) and $Da=O_b(\log(2+t))$. In the part before $M$ including $M$, choose an interval $I$ of length $\lfloor t/10\rfloor$ in one block. Every start there reaches its last vertex by at most $2w/t+2$ steps. The sum of the low digit contributions on all the steps up to that vertex belongs to $[0,U]$, where
$$
                         U=(2w/t+2)Da .
$$
We will use a sharper $U$ when $w<t$ below.

First take $w\ge t/4$. Then $U\ll_b(w/t)\log(2+t)$. If $U\ge t/10$ the asserted bound follows from $q\ge1$. Otherwise consider a fixed last vertex $z$ and the starts in $I$ reaching it. If $z$ lies in the same block, the number $n$ of steps satisfies $0\le z-x-n d_u\le U$. Since $|I|+U<d_u$, this allows at most one $n$ over all these starts. Then they span at most $U$.

If $z$ lies in the next block, put $Y=(u+1)B$ and let $n$ count the steps up to and including the first crossing of $Y$. Then
$$
         Y\le x+n d_u+U,\qquad x+(n-1)d_u<Y .
$$
This allows at most two integers $n$ since $|I|+U<d_u$. For fixed $n$, let $n'$ be the number of remaining steps. We have
$$
                  0\le z-x-n d_u-n'd_{u+1}\le U .
$$
There is at most one $n'$ since $|I|+U<d_{u+1}$. Thus a common last vertex accounts for at most $2(U+1)$ starts in $I$, whether or not there is a carry into the next block. Since $I$ contains $\gg_b t$ starts on every label, this proves (1) for $w\ge t/4$.

Finally when $w<t/4$, every $x\in I$ already has $T_e(x)>M+w$ by (6), so all permitted inputs there are last vertices. This proves (1) directly with zero accumulated error. The lower bound of (2) follows since $t^2/\log(2+t)$ is eventually increasing.

## 3. Choosing a cutoff for the upper bound

Use a sufficiently large base and a sufficiently large integer $h$ at that base. Put
$$
       P=b^h,\quad H=Dh,\quad d=P-H-b-3,\qquad k=2h+6 .
$$
Then $a=d+1$ and $s=k-1$ satisfy (3) of [AllLinearDrifts](AllLinearDrifts.md):
$$
     1\le a\le P-H-b-2,\qquad P+H+3D\le a+Ds<b^{2h+2}.
$$
Indeed the lower margin is $D-3$. By TwoExtra the first exits at $b^k$ under $T_d$ from the permitted starts below $b^{k-1}$ have counts at most $r_{\mathcal R}$ on all labels.

Let $U$ be the greatest integer with $G(U)-U\le d-e$ from [SparseBoundary, (2)](SparseBoundary.md). It satisfies $s_b(U)=d-e$ and $\log_b^*U=d-e+O_b(1)$. Choose
$$
                                 M=U b^k .
$$
Every orbit from below $M$ enters $[M,M+b^k)$ at offset below $b^{k-1}$. Indeed for its last input $v b^k+r<M$ the offset of the next step is at most
$$
       -(U-v-1)b^k-1+s_b(v)+Dk+e
           \le d+Dk-(U-v-1)(b^k-1)
$$
since $F(v)\le U+d-e$. This is also a bound on any proposed jump from below, regardless of earlier positions. The additional start at $M$ needs no entry step. The local drift in this block is $d$ and the labels match, so each class has a representative among the first visits above or at $M+b^k$. These are all through $M+b^k+d+Dk$.

Here $t(M)=d-e+O_b(1)\sim P$ since $b^k\le U$ eventually, and $b^k=b^6P^2$. For arbitrary large $X$ choose $P$ the least power at least $2(\log_b^*X+e+1)$. Then $t(M)>\log_b^*X$ eventually, so $M\ge X$ and $P=O_{b,e}(\log_b^*X)$. This proves the upper estimate of (2).

## 4. At most $m$ classes on a sequence

Only labels of period at least $2b/5$ can have $r_{\mathcal R}>\ell$. There are at most two of these since the periods sum to $m\le b-1$. Use [TwoSlopes](TwoSlopes.md) to take arbitrarily large $h$ at which the early table at $C$ works for all entrances on all such labels. The sum of their exceptional upper densities is $o_b(1)$. Keep the same $P,H,d,k,M$ as in Section 3.

On each selected label let $j_*=\lfloor0.88K\rfloor$ be the starting index in TwoSlopes. In the local block at $M$ use subblocks of width $P^2$. Choose an integer $v<b^3$ with units digit one and
$$
                          s_b(v)=b+3-C-j_* .
$$
This is possible since $|C|\le b/5$, $j_*=o(b)$ and two further digits suffice. The coefficients at prefixes $v,v+1,\ldots,v+j_*$ are precisely $C+j_*,\ldots,C$. All the actual entry offsets from Section 3 are below $d+Dk+1<P^2$ for large $h$. No intervening jump skips a subblock, and the immediately preceding one has prefix $v-1$ of digit sum one less. Its jump bound gives the required stable entrance at $v$, since the orbit has already made arbitrarily many steps. These subblocks fit well below $b^k=b^6P^2$. Consequently all the starts on this label reach one of the $\ell$ table positions within the subblocks. The other labels already have the required counts by Section 3. Summation gives at most $m$ classes with $w=b^k+d+Dk$ on this sequence. $\square$

The [integer tests](verify_cutoff_delay.py) check the leading-unit estimate, the possible two crossing counts, and the subblock and entry identities. The upper bounds are conditional only on the cited large-base hand arguments, with no assertion of an effective onset in $b$.
