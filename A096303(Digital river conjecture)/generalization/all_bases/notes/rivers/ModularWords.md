# All finite modular words on an individual digital river

Let $b\ge2$, $D=b-1=2^\alpha m$ with $m$ odd, $s=s_b$, $T_e(x)=x+s(x)+e$. Fix a permitted start $x$ at a nonnegative integer drift $e$. Write
$$
 x_i=T_e^i(x),\qquad \lambda_i=2^i(x+e)-e\pmod D.
$$
Then $x_i\equiv\lambda_i\bmod D$. The sequence $\lambda_i$ is periodic from index $\alpha$ onwards because multiplication by 2 permutes the multiples of $2^\alpha$ modulo $D$.

**Theorem.** Fix an arbitrary modulus $N\ge1$, word length $n\ge1$ and index progression $i\equiv r\bmod q$, $q\ge1$. Write $g=\gcd(N,D)$. A word $w_0,\ldots,w_{n-1}$ modulo $N$ occurs at arbitrarily large starting indices on that progression if and only if
$$
 \exists j\ge\alpha,\quad j\equiv r\bmod q,\qquad
 w_v\equiv\lambda_{j+v}\pmod g\quad (0\le v<n). \tag{1}
$$
In fact, put $H=2+e+D\lceil\log_b(M+2)\rceil$. For sufficiently large $H$, whenever $x\le M$ and (1) holds, there is such an occurrence entirely in positions
$$
 M<x_i\le x_{i+n-1}<M+H^C,\qquad C=C(b,N,n,q).
$$
This includes moduli having prime factors in common with neither $b$ nor $b-1$. The result asserts occurrence, not uniform frequency.

Necessity is immediate. We extend the construction in [IndividualWords](IndividualWords.md). There are two issues. High digits of a variable position may contribute to the residue even after fixing all its low digits. Also the prefix determining the physical block depends on the entire sequence of later choices.

## 1. A uniform law in admissible residue classes

Take a multiple $M'=D b^l Q$ of $N$ with $\gcd(Q,b)=1$, where $l\ge1$. This is possible by putting all prime factors of $N$ dividing $b$ into $b^l$. For $d=d_0+DU$, $U$ uniform on $[0,L)$, any fixed number of iterates $T_d^i(v)$ starting at $i=1$ become jointly uniform in the product of their individual classes modulo $D$, viewed inside $\mathbb Z/M'\mathbb Z$. These classes are fixed by $v,d_0$. The convergence is uniform in the nonnegative integers $v,d_0$.

More generally the assertion of [JointDigits](JointDigits.md) holds with each future uniform law restricted to its prescribed class modulo $D$. In particular the law of one row's future vector is asymptotically independent of all the preceding columns, including the observations of other rows. We detail the modifications to its proof.

Consider the triangular array there, with nonnegative intercepts, positive slopes all divisible by $D$, and first slope in the distinguished row equal to $D c$ with $\gcd(c,bQD)=1$. Every coordinate modulo $D$ is fixed by induction on the column, since $s(z)\equiv z\bmod D$. As before, prove asymptotic independence and conditional uniformity of the last distinguished coordinate in its class, with error in joint total variation. At depth one this follows by reducing $U$ modulo $b^l Q$.

At larger depth first split $U$ into its classes modulo $DQ$, writing $U=u_0+DQ\,V$. Absorb $u_0$ into the intercepts and multiply all slopes by $DQ$. The first distinguished slope is still a unit modulo $b$ since $D$ is coprime to $b$. Apply the two cuts in Section 1 of JointDigits to $V$. At the second cut, with notation as there, each original observation differs from the corresponding low part $X_{a,i}$ by
$$
 P Q_{a,i}+P_1(p_{a,i}+c'_{a,i}v),
$$
where $c'_{a,i}$ is the slope after conditioning. This difference is constant modulo $M'$ in the conditioned experiment. Indeed $P_1$ is a multiple of $b^l$ for large $L$, and $DQ\mid c'_{a,i}$. This is why merely observing the low digits without the initial split would not suffice.

Every slot change in Section 2 of JointDigits is divisible by $D$: the two products differ by a multiple of $D$ and have the same outgoing quotient. At the reference slot of first slope $a=c'_{a_*,1}$ the change is $DR-1-s(a-1)$. Make it divided by $D$ congruent to one modulo $bDQ$ by choosing
$$
 R\equiv 1+(1+s(a-1))/D\pmod{bDQ}
$$
sufficiently large. In the remaining rows use $(bDQ)^2$ slots each, selecting $bDQ$ with the same reference change divided by $D$ modulo $bDQ$. This preserves the desired congruence of the total and all partial sums in each row can be made positive by increasing $R$ as in that proof. Thus when the first column is removed, the new slopes are positive multiples of $D$ with the first distinguished slope divided by $D$ a unit modulo $bDQ$. All slopes lie in a fixed finite set. The binomial averaging and induction in Section 3 of JointDigits now apply. Each conditional translate of the last low part is uniform up to the uniform error on the same physical class modulo $D$. Mixtures preserve this conclusion. This proves the extended law.

## 2. Keeping track of the physical prefix

Choose $j$ as in (1), and take $q'$ a common multiple of $q$ and the eventual period of $\lambda$. It suffices to produce the word at an index congruent to $j\bmod q'$ after stabilization. Lift each $w_v$ to a residue $\tilde w_v\bmod M'$ satisfying $\tilde w_v\equiv\lambda_{j+v}\bmod D$. The congruences are consistent by (1).

At a block of local drift $d_i$ record the triple
$$
 (v,a,z)=(\text{entry offset},\ \text{entry index modulo }q',\
               \text{physical block origin modulo }M').
$$
In this proof, for an index class $a$ write $\bar\lambda_a$ for the value at indices at least $\alpha$ in the class. Keep only triples satisfying
$$
 z+e\equiv d_i\pmod D,\qquad z+v\equiv\bar\lambda_a\pmod D . \tag{2}
$$
At the first tested block include all possible $z$. Before choosing the drift its residue modulo $D$ is already fixed by (3) of IndividualWords. If a pair of entrance and origin is not physically realized, keeping it causes no harm.

Let $1\le h\le q'$ be the positive waiting time to the index class of $j$. The desired local word at steps $h,\ldots,h+n-1$ has letters $\tilde w_i-z$ for $0\le i<n$. By (2) all these residues are in the correct classes modulo $D$. Section 1 therefore gives a fixed positive success fraction for the $L$ possible drifts when $L$ is sufficiently large. One can take
$$
 \eta=\tfrac12(D/M')^n .
$$
If the test fails and the first exit occurs after $u$ steps with new offset $v'$, the next triple is
$$
 (v',\,a+u,\,z+b^{k_i})
$$
with the last two components taken modulo $q'$ and $M'$. This update uses only choices already made. In particular (2) persists because $d_{i+1}\equiv d_i+1\bmod D$.

Use the construction of Sections 2–3 of IndividualWords with these triples. Take $\lceil3\eta^{-1}\log(4q'M'H)\rceil$ tests to exhaust the at most $2q'M'H$ entries. Each first exit from block zero takes more than $\alpha$ steps from any initial entry below $2H$, since its width is at least $H^2$ and all steps are below $2H$. Thus the eventual index classes suffice at the first tested block. After placing the physical prefixes, the actual origin residue is one of those included, and every local success on that triple gives the required physical residues. The exponent of the final width bound depends only on the fixed data. $\square$

## 3. A finite-observation form of the conjecture

For two permitted starts at the same drift, the following are equivalent.

1. Their shifted residues lie on the same doubling cycle modulo $m$.
2. For **every** modulus and length, the sets of words occurring arbitrarily late on the two rivers coincide, with independent starting indices.
3. For every modulus and every length the two rivers have some arbitrarily late common word, with independent starting indices.

Indeed the eventual cycle modulo $D$ is the unique lift of the cycle modulo $m$ into the multiples of $2^\alpha$, and the theorem applies with $q=1$. Conversely take modulus $m$ and length one. Thus the remaining coalescence direction asks whether equality of all these finite languages forces a common actual value **for these particular maps**. There is no general implication from agreement modulo arbitrarily large integers to equality when the observation times are unbounded.

For example, if $\gcd(N,D)=1$ then every river sees every finite word modulo $N$, in every index progression. In contrast the modulus $D$ itself gives exactly the rotations of one eventual periodic word when no index restriction is imposed. These conclusions apply to every start, including orbits which have not been shown to meet a selected representative.

## 4. A growing modulus for single visits

There is a separate quantitative conclusion which uses no distribution estimate. It applies to a single letter, with no restriction on the index. Fix $e$ and let
$$
 h=\lfloor\log_b M\rfloor,\qquad
 p=\begin{cases}4D,&b\ge11,\\57D,&b<11.\end{cases}
$$
For all sufficiently large $M$, **every** permitted start $x\le M$ visits every residue modulo every $N$ with
$$
 (N,D)=1,\qquad 1\le N\le h/(1+\log h)^{p+3}
$$
inside
$$
 (M,M+M^{1-1/(128b)}). \tag{3}
$$
The construction can depend on the residue and the modulus. All the resulting subintervals fit in (3).

### A short list of possible inputs

Take $P=b^a$ to be the largest power at most $Dh/8$. Put $c=3D$ if $b\ge11$ and $30D$ otherwise. At
$$
 d_0=P-Da-c,\qquad k_0=(\lceil\log_2 b\rceil+4)a+2,
$$
the first exits at $b^{k_0}$ from the full interval $[0,d_0+Dk_0)$ at drift $d_0$ have at most $R=O_b(a^p\log(2+a))$ distinct offsets. Indeed the first $bP$ steps fit before that boundary, starting at most at $P+O_b(a)$. Apply [SparseClocks, Section 2](SparseClocks.md). For $b\ge11$ the two margins in that proof can be taken to be $3D$ for the crossing and $D$ for the ceiling, by [ShortMargins](../comparison/ShortMargins.md). Their sum is the new marking threshold $4D$, and the reverse coefficient $D-3D$ is below the required $-D$. All counting and stopping rules are unchanged.

Let $R$ now denote the actual number of these exits. With the stated cutoff for $N$, we have $RN=o(P)$ uniformly. Write $N=N_b Q$ with all prime factors of $N_b$ dividing $b$ and $\gcd(Q,b)=1$. Then $N_b\mid b^{k_0}$ for large $h$, since $k_0\ge \log_2 h$ eventually. Also $D$ is invertible modulo $Q$.

### Choosing the tests before placing them

Let $K=\lfloor (1-1/(64b))h\rfloor$, and take $A=U b^K$ to be the first multiple strictly above $M$. Write $E=e+s(U)$. Then
$$
 E\le e+D(h-K+2)\le P/4
$$
eventually, since $P>Dh/(8b)$. The interval $[A,A+b^K)$ fits in (3). We will impose $Y_1\equiv0\bmod N$ on the origin of the first test. Thus while choosing the tests we know the origin residues by the recursion $Y_{i+1}\equiv Y_i+b^{k_i}\bmod N$.

Starting with the $R$ offsets above and prescribed target residue $w$, use (3) of IndividualWords with $1\le\tau_i\le N$. At test $i$ select one remaining entrance $v$ and solve
$$
 Y_i+v+s(v)+d_{i-1}+1-D\tau_i\equiv w\pmod N .
$$
The coefficient is a unit modulo $N$, so this eliminates at least that entrance by the first step. Follow each other offset through its first exit to obtain the next list. All steps are positive since $d_i\ge d_0-DRN>E$ eventually. Their sizes below the respective boundaries are bounded by $d_i+Dk_i=d_0+Dk_0+i=O_b(P)$, and every block width exceeds this by an unbounded factor. There are $t\le R$ tests with $k_t\le k_0+RN=o(P)$.

### The last prefix

It remains to place the tests with the imposed residue. Choose a positive integer $V_t$ with
$$
 s(V_t)=d_t-E=:S,\qquad b\nmid V_t,\qquad
 A+V_t b^{k_t}\equiv\sum_{i=1}^{t-1}b^{k_i}\pmod Q .
$$
The last congruence specifies a single residue for $V_t$ (it is void if $Q=1$). Here $P/2\le S\le P+o(P)$ eventually and $Q=o(P)$. Put a digit 1 at the units place and one digit 1 in each of the $Q-1$ pairs of positions $(2j+1,2j+2)$ for $0\le j<Q-1$. Put the remaining $S-Q$ units of weight above these positions, using maximal digits and one possible partial digit. Each pair can independently add $Db^{2j+1}$ to the initial choice, a generator modulo $Q$. Adding a choice of zero or a generator to a proper nonempty subset increases its cardinality, since otherwise it would be invariant under a generator. Thus the $Q-1$ choices cover all residues. The length of $V_t$ is at most $S/D+2Q+2$.

Use $V_{i-1}=V_i b^{\tau_i}-1$ and $Y_i=A+V_i b^{k_i}$. We obtain $Y_1\equiv0\bmod Q$, and $Y_1\equiv0\bmod N_b$ is automatic. The entire construction fits inside the chosen block since
$$
 S/D+2Q+3+k_t\le h/8+o(h)<K .
$$
At $Y_0$ every orbit from below $M$ enters at offset less than $d_0+Dk_0$: its last step starts in the preceding block of width $b^{k_0}$ by the digit length bound $O_b(h)$, and that block has drift $d_0-1$ since $V_0$ has nonzero units digit. Thus the $R$ offsets cover every actual entrance into the tests. This proves (3). $\square$

## 5. One-step collisions of increasing separation

For any fixed $0<\epsilon<1$ and all sufficiently large $M$, each orbit as in Section 4 has the following property for **every** positive multiple $g$ of $D$ with
$$
 g\le(1-\epsilon)D\log_b h .
$$
At some point $z$ of that orbit in (3) we have
$$
 T_e(z)=T_e(z+g).
$$
In fact put $R=(g+1+s(g-1))/D$, an integer by the congruence for digit sums. Then $b^R>g$ and $b^{R+1}\le h^{1-\epsilon+o(1)}$ uniformly. Apply Section 4 to prescribe $z\equiv b^R-1\bmod b^{R+1}$. Addition of $g$ removes $DR$ units of digit sum and adds $1+s(g-1)$, proving the claim. This chooses a neighbor of a visit to a fixed river. The neighbor need not lie on a second, previously specified trajectory.

The [finite checks](verify_modular_words.py) test the prefix placements, the progression for a single visit, and the collision identity. The small word census checks the necessary congruences and reports missing words at a fixed cutoff rather than assuming every allowed word appears early. For example, a pair of residues can require an increment larger than every digit sum encountered so far. None of these samples proves the sufficiency in (1).
