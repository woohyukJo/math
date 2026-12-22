# A finite automaton cannot select persistent rising edges on a positive fraction of inputs

Fix $b\ge2$, $D=b-1$, $s=s_b$, $m$ the odd part of $D$, and $T_d(x)=x+s(x)+d$. We study the dependence of a starting point $x$ on the drift $d$. In [RankDensity](RankDensity.md) the relevant pairs are $x,x+m$ with $T_d(x+m)>T_d(x)$, called rising edges.

## 1. Statement

A finite graph has designated initial and final vertices. Each edge carries a pair of digits in $\{0,\ldots,b-1\}^2$. A path of length $h$ spells an input $d$ and an output $x$, most significant digits first, with leading zeros allowed. A path is accepted if it begins and ends as designated. Suppose that for each input word there are at most $K$ accepted paths, with $K$ independent of the length.

**Theorem.** For any integers $N(h)\to\infty$, the number of accepted paths of length $h$ satisfying
$$
 T_d(x+m)>T_d(x),\qquad T_d^{N(h)}(x+m)\ne T_d^{N(h)}(x)
 \tag{1}
$$
is $o(b^h)$.

This includes arbitrary deterministic synchronous digit selectors with finitely many states. There is no assumption that nearby inputs have nearby outputs. A statement about arbitrary finite algorithms with unbounded memory would be much stronger.

The main step is explained in [BlockVariation](BlockVariation.md). If no orbit digit gains an independent uniform component, changing a high word must eventually leave every digit sum unchanged with high probability. Two adjacent words at a carefully chosen input time contradict that conclusion. Here we first establish the probability law and explain its application to the graph.

## 2. Passing to paths infinite to the left

Suppose the conclusion fails along a sequence of lengths, with at least $\epsilon b^h$ paths satisfying (1). Sample uniformly from **all** accepted paths at each length. Thus the event in (1) has probability at least $\epsilon/K$. Take a subsequential weak limit of the following data:
* the path $\omega$ viewed from the units end, with positions numbered $0,1,\ldots$ toward the left,
* all orbit coordinates $z_i=T_d^i(x)$ as elements of $G=\varprojlim \mathbb Z/b^j\mathbb Z$, for $i\ge0$,
* a flag for (1).

We may pad the left end with a dummy symbol before taking the limit. These are compact countable products. The limiting path has no dummy symbols. Every cylinder specifying $u$ input digits has probability at most $K b^{-u}/\epsilon$ by counting input words. In particular every fixed finite input word occurs arbitrarily far to the left almost surely, even when restricted to any specified arithmetic progression of positions. Indeed the corresponding fact for independent uniform digits follows by taking disjoint trials, and the cylinder bound gives absolute continuity with respect to that law.

There are finitely many strongly connected components. An infinite path eventually stays in a single such component toward the left, since it cannot return to one after leaving it. Choose one component $\mathcal C$ on which the flag is one with positive probability. Condition on the eventual component, **not** on the flag. The input digit law is still absolutely continuous. In particular every input word can be spelled in $\mathcal C$.

For every fixed interval of digit positions and every pair of equal-length paths there with the same endpoints, one may exchange these words, leaving all other edges unchanged. This is a measure-preserving partial bijection on the path marginal, by uniform sampling and passage to the limit on cylinders. The eventual component is unchanged. If the interval begins at position $R$ from the units end and the word changes the two integers by $(b^R v,b^R u)$, input first, then the orbit changes by (1) of [CarryAction](CarryAction.md) with
$$
 a_i=b^R(u+iv). \tag{2}
$$
For the projected law through coordinate $i$, this transformation rule holds as soon as all **earlier** orbit coordinates avoid eventually constant strings almost surely. Indeed the finite path change is a bijection and the update of each projected residue is locally constant once its finitely many earlier carries stop. One may take a joint limit of the path and its exchanged copy to pass the rule first, and then condition on the eventual component. At coordinate zero the rule is just translation and needs no hypothesis. We will also restrict by invariant events of earlier coordinates, which preserve the rule and absolute continuity of the input path marginal.

## 3. Substitutions that move a given coordinate

For each fixed $i\ge0$ some pair of words with the same endpoints and length in $\mathcal C$ must have $u+iv\ne0$. Otherwise the value of $x+id$ for words inside $\mathcal C$ depends only on their length and endpoints. To justify the exclusion, fix an integer $s_0$ and consider the event that all edges at positions $s_0$ and higher lie in $\mathcal C$. At finite length require this only for the $L$ positions starting at $s_0$. Fix the entire upper path preceding these $L$ edges, the endpoints of the middle path and the last $s_0$ edges. On this choice the output satisfies $x=A-id$ for a fixed intercept $A$, as the middle path varies. The input lies in a consecutive interval of length $b^{L+s_0}$.

For a fixed input prefix and terminal vertex of the upper path there are at most $K$ possible upper paths that admit completion. Appending one common completion proves this bound. Hence at length $h\ge L+s_0$ there are at most $C(s_0)b^{h-L-s_0}$ choices of the fixed data. Each full input has at most $K$ accepted paths. For any $\delta>0$, [RealLines, Section 1](RealLines.md) makes the fraction of flagged inputs in each such interval at most $\delta$ for $L$ sufficiently large and then $h$ sufficiently large. Indeed the time needed there is fixed before sending $h$ to infinity. Thus the unconditional probability of a flag with the specified finite component condition is at most $C(s_0)K\delta/\epsilon$. Pass to the limit, then let $\delta$ tend to zero. The union over $s_0$ contradicts our choice of component.

We also use the following elementary path-length fact. In a finite strongly connected graph with a cycle, let $P$ be the gcd of lengths of closed walks based at one vertex. The same gcd works at every vertex, by inserting closed walks between a fixed path to a vertex and a fixed return path. All path lengths between any two given vertices agree modulo $P$, by appending a return path. All sufficiently large lengths in that class occur: finitely many closed walks have gcd $P$, and their lengths generate all sufficiently large multiples of $P$ by addition. For the last claim divide by $P$ and use that nonnegative combinations give every residue modulo one of the lengths (a submonoid of a finite group is a subgroup). Then add copies of that length. Take the maximum threshold over the finitely many vertex pairs.

Consequently, for each $i$ there is a fixed slot length $F$ such that for any endpoints of a length-$F$ path in $\mathcal C$, at least two words in that slot give different values of output plus $i$ times input. Insert the pair from the first paragraph using a fixed connecting path from the left endpoint and a sufficiently long connector to the right endpoint. The difference is multiplied by a power of $b$ and remains nonzero.

## 4. What happens if high words act by translations

At stage $i$, the base consists of the path and $z_0,\ldots,z_{i-1}$. Use the following property of the law through $z_i$:

For each fixed pair of exchangeable words in $\mathcal C$, when placed at position $R\to\infty$, the probability on its domain of an exception to
$$
 z_j'=z_j+b^R(u+jv),\qquad 0\le j\le i, \tag{3}
$$
tends to zero. Here and below probability on a domain means the mass of the event intersected with the domain. The property holds at stage zero by (2).

Suppose it holds at $i$. We show that $z_i$ has no atoms and that for fixed $a\in\mathbb Z$ the random variables $\phi(z_i,b^R a)$ are tight as $R\to\infty$. The latter means that arbitrarily small limiting upper tail probabilities can be obtained by a fixed bound.

For any fixed $C>0$ consider an interval of at most $C b^R$ consecutive residues modulo $b^{R+M}$. The interval may depend on $R,M$ but is fixed independently of the sample. We claim that the limiting upper probability that $z_i$ belongs to it modulo that power tends to zero as $M$ increases. Use the slots from Section 3. Choose $A$ so $b^A>C+1$, and a stride $E\ge F$ so $b^E$ exceeds the magnitude of every possible difference $u+iv$ in a slot. Put slots at $R+A+jE$, $0\le j<J$, with $M\ge A+JE$. Send $R$ to infinity first for fixed $J$. All slots lie in $\mathcal C$ except on an event of vanishing probability.

Average over replacements of each slot by a uniform choice with its same endpoints in $\mathcal C$. This preserves the law of the observed coordinates by the partial bijections. For fixed $J$ the number of possible replacement sequences is bounded independently of $R$. With probability $1-o(1)$ all replacements act as (3) throughout these slots, by a finite union bound and invariance under each exchange. In particular we can compare the resulting average with the one computed by adding just the pure translations for every slot. Given the starting point, expose the new words from low to high. At slot $j$, reduce modulo $b^{R+A+(j+1)E}$. The higher slots do not change this residue. Two choices of this word give residues separated on the circle by at least $b^{R+A+jE}$, so at least one choice misses the projected interval. If the number of words for any endpoints is at most $K_*$, the conditional probability of passing this necessary test is at most $1-1/K_*$. The final probability is at most $(1-1/K_*)^J+o(1)$. This proves the claim.

A single prescribed residue at every depth thus has probability zero. To bound $\phi(z_i,b^R a)$, a carry or borrow beyond the $M$ affected places above position $R$ requires a residue within $|a|b^R$ of a boundary modulo $b^{R+M}$. Off that event the absolute digit change is at most $DM$. This proves tightness and justifies the exact partial bijection rule through the next coordinate.

## 5. An independent tail on the absolutely continuous part

Continue from (3) at stage $i$. Write $\beta$ for the path and the coordinates through $z_i$, and $\nu$ for its law. The projection to $(\beta,z_{i+1})$ has a Lebesgue decomposition relative to $\nu\times m_G$. Both parts are invariant under all word exchanges. Indeed an exchange preserves $\nu$ between its base domain and range and acts on $z_{i+1}$ by translation by an integer determined by the base. Apply uniqueness of decomposition on each domain. A common invariant carrier of the singular part is obtained by taking the union of a null carrier under the countably many finite compositions of exchanges.

If the absolutely continuous part is positive, restrict to the complement of that carrier and normalize. With the new base marginal the first projection is still absolutely continuous relative to the product, by factoring the original density through the new marginal. We show that all coordinates beyond $z_{i+1}$ are independent Haar, jointly with the base and $z_{i+1}$.

Here is the partial transformation version of [CarryAction, Section 2](CarryAction.md). On the remaining coordinates beginning at $z_{i+1}$ an exchange acts by (1) of that note with shifts determined by the base. By (2) and (3), outside an event of domain mass $o(1)$ its first shift is
$$
 b^R(u+(i+1)v)+\phi(z_i,b^R(u+iv)). \tag{4}
$$
The second term is tight by Section 4. Thus on any exchange with $u+(i+1)v\ne0$ the absolute first shift tends to infinity in probability on its domain. These statements persist under the normalized restriction.

Choose the slot length of Section 3 for $i+1$ and take all ordered exchanges in that slot with nonzero difference at $i+1$. At each $R$ their **ranges** cover every path with this slot inside $\mathcal C$. Consider an integrable density invariant on all those domains relative to the new base marginal times product Haar on the remaining coordinates. For any low-digit approximation $g$ with error $\epsilon$ in $L^1$, the proof of (3) in CarryAction bounds the integral of its absolute difference under $S_{D e^{(1)}}$ on each base range by $4b^3\epsilon+o(1)$. Indeed the proof needs only preservation between domain and range, a common base for the two inputs in the digit replacement and a large first shift outside a small exceptional set. The sign is immaterial to the fiber integral. Both domain and range are specified in the base. Integrals over exceptional ranges tend to zero by absolute continuity of the integral.

Sum over the fixed finite list and let $R$ increase. Since the uncovered base mass tends to zero, the bound on the entire product is $O(\epsilon)$. Thus the density is invariant under the new constant shift. The subsequent constant shifts and removal of coordinates are exactly as in CarryAction. Apply this to the density obtained by retaining the next coordinate only modulo a finite power, inducting as in Section 3 there. At each step the preceding coordinates are atomless. More precisely, the joint graph of each fixed exchange in the original weak limit satisfies the update wherever the earlier carries stop. Restriction by the invariant event on the earlier projection therefore gives the required identities almost surely for this induction.

On this part the flag must be zero almost surely. By the time the independent tail begins the gap from $x$ to $x+m$ has become a finite signed integer divisible by $m$, because the reference digits encountered so far avoid the exceptional strings. Conditional on all preceding coordinates the [carry process](CarryProcess.md) is absorbed with probability one. At each finite absorption time the conclusion is locally determined by finitely many digits when the carries stop. Thus no flag for (1) can survive there in the limit, since $N(h)\to\infty$. This reasoning uses the law of the trajectories before conditioning on the flag.

## 6. The singular part forces vanishing digit differences

Restrict instead to the singular carrier from Section 5 and normalize. Its mass must be positive if the flag has positive mass. This retains a positive flag probability, preserves all the exchange rules already established, and keeps (3) and tightness. Relative to its own base marginal the new joint law of $(\beta,z_{i+1})$ is still singular. In particular its conditional laws $\kappa_\beta$ for $z_{i+1}$ are singular relative to Haar almost surely, by taking sections of the product-null carrier. These conditional laws can equivalently be formed from the conditional probabilities of the countably many digit cylinders.

For a fixed word exchange at $R$, write $\beta'$ for the changed base. By invariance the conditional laws at $\beta'$ and $\beta$ differ by translation by the first shift in (4) whenever (3) holds. This follows by integrating over arbitrary base subsets of the domain, since the base map is invertible. For each fixed power $B=b^r$, the difference between the two conditional probability vectors modulo $B$ tends to zero in $L^1$ on the domain. Indeed each coordinate of that vector can be approximated in $L^1$ by a function of finitely many path digits and low digits of the preceding orbit coordinates. Such a function is unchanged under (3) for large $R$, and the approximation cost on the image is bounded by the same whole-space error.

Fix a nonzero integer $a$. A singular conditional law cannot be invariant under translation by $a$: at each modulus it would be dominated by $|a|$ times uniform, as in [RealLines, Section 2](RealLines.md). Hence for almost every $\beta$ the distance from its translate by $a$ is positive at some finite modulus. For any $\epsilon>0$ we can fix one modulus and one positive lower bound for that distance outside base mass $\epsilon$, by increasing the modulus and decreasing the lower bound. For large $R$ the first term in (4) vanishes modulo this modulus. On the event that the second term equals $a$, the two conditional vectors would therefore be separated by that lower bound except on the small exceptional sets. By the $L^1$ convergence the limiting upper probability of this event is at most $\epsilon$. Use tightness of the second term and let $\epsilon$ decrease. We obtain, for every fixed exchange,
$$
 \Pr\big(\text{exchange domain and }\phi(z_i,b^R(u+iv))\ne0\big)\longrightarrow0 .
 \tag{5}
$$
By (4) this gives (3) also at $i+1$. This completes the induction step.

We have proved that if the flag has positive probability, then after finitely many invariant restrictions we can have (3) and (5) through **any prescribed finite time**. Earlier estimates of probability tending to zero are preserved by restriction to a fixed positive mass. We never intersect infinitely many positive-mass events. The [two-block argument](BlockVariation.md) gives a single finite time, depending only on the component and the base, where (3) and (5) are incompatible. This proves the theorem. $\square$

## 7. Implications for the conjecture

At $X=2^v$ let $X\le d<2X$ and choose $k=8bX+6\lfloor(2X-d)/2\rfloor$ as in [RankDensity](RankDensity.md). For each fixed label, a witness is a rising pair with distinct exits at $b^k$ on the domain $x,x+m<d+Dk$. Use equal-length digit strings for $d,x$, padding with zeros on the left, of length
$$
 h=\lceil\log_b((8bD+6D+3)X)\rceil .
$$
Thus $b^h=O_b(X)$. Both paths stay below the boundary for at least $h$ steps, since the start and all step sizes below the boundary are $O_b(X)$. The theorem with $N(h)=h$ shows that only $o(X)$ drifts can have even one witness supplied by any fixed graph with boundedly many paths per input. In fact for fixed bounds on the numbers of states and accepted paths one may choose the graph **after** seeing the exit maps. There are only finitely many deterministic automata of that size over the fixed pair alphabet, and a finite union of the exceptional sets still costs $o(X)$.

In particular if a counterexample exists on this label, one needs an unbounded number of states to select witnesses on any fixed positive fraction of these drifts. The same holds if $\rho(d_*)>1$ for even one drift on the label and a selector is required to cover almost all the drifts, since RankDensity then forces witnesses at that frequency.

**Recognition also suffices.** Suppose instead that a bounded-state deterministic automaton recognizes the exact set of qualifying pairs at each of infinitely many dyadic scales. It may accept other words outside the specified length, and may be chosen anew at each scale. Only accuracy on the input range being tested is needed, with all padded outputs for those inputs considered.

For each such automaton retain only the lexicographically first accepted output of each input, at every length. This is still a bounded-state regular language of pairs. Indeed a finite automaton can guess a second output letter by letter, record lexicographic order and run the original machine on that candidate. Subset construction and complementation exclude the existence of a smaller accepted output, while a second copy checks acceptance of the displayed pair. The deterministic result has at most one accepted path per input. This proves that bounded-state recognition on infinitely many scales would rule out a counterexample on the label.

There is no proof here that the exit test admits such a recognizer. The available algorithms store tables growing with the scale. The result concerns ordinary finite automata reading the two digit strings synchronously, with no advice tracks. It does not imply undecidability or exclude unrestricted algorithms.
