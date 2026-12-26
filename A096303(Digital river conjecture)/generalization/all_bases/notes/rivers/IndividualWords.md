# Prescribed low digits on every individual river

Fix $b\ge2$, $D=b-1$, $s=s_b$, $T_e(x)=x+s(x)+e$, with $e,x\in\mathbb N$ and $x+e>0$. Write $x_i=T_e^i(x)$. For integer $M\ge1$ set
$$
 H=2+e+D\lceil \log_b(M+2)\rceil.
$$

**Theorem.** Fix $l,n,q\ge1$. There is a constant $C=C(b,l,n,q)$ such that for every sufficiently large $H$, every permitted $x\le M$, every residue $r\bmod q$ and every word $w_0,\ldots,w_{n-1}$ in $\mathbb Z/b^l\mathbb Z$, there is an $i\equiv r\bmod q$ with
$$
 M<x_i<\cdots<x_{i+n-1}<M+H^C,\qquad
 x_{i+j}\equiv w_j\pmod{b^l}\quad(0\le j<n). \tag{1}
$$
For $n=1$ the position inequalities simply mean $M<x_i<M+H^C$.

In particular every individual orbit sees every finite word of suffixes infinitely often, even on restricting the **starting index** of the occurrence to any arithmetic progression. For a fixed drift the gaps in position between successive such occurrences are bounded by a power of the logarithm of position. The assertion gives no limiting frequencies.

[LowDigits](LowDigits.md) uses random starts. Here the starting point is arbitrary, and the drift of the actual river is fixed. The input from [DigitSteering](DigitSteering.md) is a uniform estimate over an auxiliary progression of drifts. The argument uses the successive blocks in [CommonPair](CommonPair.md), with a bounded choice at each stage.

## 1. One test at a block entrance

Put $B=b^l$ and $\eta=1/(2B^n)$. There exists a fixed integer $L$ with the following property. Take any $v\ge0$ and choose $d$ uniformly from $L$ nonnegative drifts in arithmetic progression of difference $D$. For any $1\le j\le q$,
$$
 \Pr\big(T_d^{j+i}(v)\equiv w_i\bmod B\text{ for }0\le i<n\big)\ge\eta. \tag{2}
$$
Indeed [DigitSteering, Theorem 1](DigitSteering.md) at shift zero gives asymptotically independent uniform residues through time $q+n$, uniformly over the start and progression. We need just a fixed $L$ large enough for total variation error at most $\eta$. It matters that no residue is required of $v$ itself.

If the visit to $v$ occurs at index $a$ modulo $q$, take the unique $1\le j\le q$ with $a+j\equiv r\bmod q$. It follows that for any finite list of pairs $(v,a)$, **one** of the $L$ drifts realizes the desired test for at least an $\eta$ fraction of the list. Average the number of successes, without any independence assumption between the pairs.

## 2. A finite sequence that covers every entrance

Fix the desired word and starting residue. Let
$$
 m_0=\left\lceil 3\eta^{-1}\log(4qH)\right\rceil,\qquad
 k_0=\lceil 2\log_b H\rceil,\qquad
 K=k_0+(2D+2)Lm_0+6 .
$$
Take the first multiple $A=U b^K$ strictly above $M$ and put $E=e+s(U)$. The whole interval $[A,A+b^K)$ lies in $(M,M+H^C)$ for some $C=C(b,l,n,q)$, since $K=O_{b,l,n,q}(\log H)$. Also $E\le H+O_b(1)$ since $U\le M+1$. All steps of permitted points below $A+b^K$ have size at most $H+O_{b,l,n,q}(\log H)<2H$ eventually, by the bound on the digit length.

Start with
$$
 d_0=E+2DLm_0+1.
$$
At test number $i=1,\ldots,m_0$ choose an integer $1\le\tau_i\le L$ and set
$$
 k_i=k_{i-1}+\tau_i,\qquad
 d_i=d_{i-1}+1-D\tau_i . \tag{3}
$$
Every choice gives $d_i>E$ and
$$
 d_i+Dk_i=d_0+Dk_0+i<2H.
$$
The block with index zero is used only to provide the initial entrances. At block 1, before choosing its parameter, keep all $0\le v<2H$ and $a\bmod q$ as possible entrance pairs.

At each test all $L$ possible drifts in (3) form a progression as in (2). All $q+n$ steps being tested fit in the block whatever its exponent, since the width is at least $H^2$ and all steps below the end of that block at its local drift are less than $2H$. Choose a parameter realizing the test for at least an $\eta$ fraction of the current pairs and discard those pairs. For every remaining pair follow $T_{d_i}$ from $v$ through its first position at least $b^{k_i}$, say $b^{k_i}+v'$ after $j'$ steps. Pass the pair $(v',a+j'\bmod q)$ to the next block. Here $v'<2H$. The list can be treated as a multiset. After $m_0$ tests its size is at most
$$
 2qH(1-\eta)^{m_0}<1 .
$$
Thus the list is empty. If it empties early, choose the other parameters arbitrarily. These are finite choices on local offsets. We now verify that they are simultaneously realized inside the one original river, even though its first entrance might depend on every choice.

## 3. Realizing the sequence

Take $V_{m_0}$ to be the base-$b$ repunit with $d_{m_0}-E$ digits and, in decreasing order, set
$$
 V_{i-1}=V_i b^{\tau_i}-1.
$$
All $V_i$ have a nonzero final digit. Thus $s(V_i)+E=d_i$ by (3), and
$$
 Y_i=A+V_i b^{k_i},\qquad
 Y_{i-1}+b^{k_{i-1}}=Y_i .
$$
The last endpoint is below $A+b^K$. Indeed $d_{m_0}-E\le 2DLm_0+1$ and $k_{m_0}\le k_0+Lm_0$. For an offset $0\le v<b^{k_i}$ the actual identity is
$$
 T_e(Y_i+v)=Y_i+T_{d_i}(v).
$$
It holds through the outgoing step, since the input splits into three digit fields. Each $Y_i$ is divisible by $B$ for large $H$.

Every orbit from $x\le M$ crosses $Y_0$ with offset below $2H$ by strict increase and the step bound in Section 2. It therefore enters block 1 with one of the listed pairs, using its actual index modulo $q$. Its offsets and indices are exactly the ones propagated there until a success. At that success the local low digits are the physical low digits. This proves (1). $\square$

## 4. Phase and long-run consequences

Let $m$ be the odd part of $D$. Since $x_i+e\equiv2^i(x+e)\bmod m$, one can prescribe the starting phase to be any phase of the initial cycle, by taking $q$ equal to its period. With $q$ a multiple of the period one can also impose any compatible time residue. The theorem prescribes an arbitrary word of low digits at the same time. For example every permitted orbit visits every residue class modulo $b^l$ arbitrarily far along each phase.

One can also ask for a word at indices $i,i+q,\ldots,i+(n-1)q$ by completing the intervening letters arbitrarily. In particular the low digits on every arithmetic subsequence contain every finite word.

At fixed $e$ the assertion applies also to gaps in time. For large $i$, $x_i=O_{b,e,x}((i+1)^2)$ by the elementary bound $s(x)=O_b(\sqrt{1+x})$ and induction. Applying (1) at $M=x_i$ gives the next occurrence within $O_{b,e,x,l,n,q}((\log(2+i))^C)$ steps. One cannot infer normality from this bound.

## 5. Whole neighborhoods on a specified orbit

For every fixed radius $R$ there is a number $N=N(b,R)$ with the following property. Arbitrarily far along any permitted orbit, and on any one prescribed subsequence of indices modulo a fixed $q$, there is an index $i$ at which
$$
 T_e^N(x_i+v)=T_e^N(x_i+v')
 \quad\Longleftrightarrow\quad m\mid v-v'
 \qquad(-R\le v,v'\le R). \tag{4}
$$
We can use the position bound in (1) with an exponent depending only on $b,R,q$. In particular these neighborhoods can be centered on a specified river, rather than only at a chosen starting place.

Here is a direct construction of the required finite word. At time zero let $E=[-R,R]\cap\mathbb Z$ be the set of displacements relative to the reference start. Always retain 0. At a later step choose a power $B'=b^k$ and a reference residue $u$ with $0\le u+z<B'$ for all $z\in E$. For every actual reference point with this residue the new relative positions are exactly
$$
 z\ \longmapsto\ F(u+z)-F(u).
$$
Indeed the common high digits and $e$ cancel. First take $\alpha$ arbitrary such steps, enlarging $B'$ as needed. Corresponding differences then are divisible by $D$ whenever the initial difference was divisible by $m$, since differences double modulo $D$.

If a distinct pair $z<z'$ with such a difference remains, put $g=z'-z$, $v=\nu_b(g)$, $j=(g+s(g))/D$ and $a=v+j$. As in [ChosenDrift, Section 4](ChosenDrift.md), $j$ is at least the digit length of $g$. Choose $C$ large with $\nu_b(C)=a$ and put $u=C-b^v-z$. Enlarge $B'$ to contain all the translated points. Then
$$
 F(C-b^v)-F(C)=Dj-1-b^v=g-b^v+s(g)-1=F(C+g-b^v)-F(C).
$$
Thus the chosen pair merges. After at most $2R$ such decreases no further pair is required. All offsets with different initial residues modulo $m$ remain distinct. Pad the construction with an arbitrary step if it is empty. Raise all chosen moduli to the same maximum power by selecting any lifts of the reference residues. Equation (1) supplies that word on the reference orbit, proving (4).

The distinction between time and position is relevant here. If two permitted orbits of the same label never meet, choose a phase they both visit. For every fixed $R$, in every sufficiently large interval of the form above the first orbit has a point of this phase at distance greater than $R$ from **every** point of this phase on the second orbit. In particular two orbits on one label meet if and only if the distances from the visits of one to the set of visits of the other in a common phase are bounded. For the forward implication the tails agree and there are only finitely many earlier visits. The proof does not give this boundedness for arbitrary pairs.

The [finite examples](verify_individual_words.py) propagate small lists of entrance pairs, then repeat the calculation on physical integers after placing the chosen blocks. They allow a hit anywhere in the tested block and do not estimate the asymptotic constants.
