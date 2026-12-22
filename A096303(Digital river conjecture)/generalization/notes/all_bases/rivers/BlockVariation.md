# Two word substitutions force a digit-sum change

This is the combinatorial step in [FiniteSelectors](FiniteSelectors.md). We work in one finite strongly connected component $\mathcal C$ with input and output digits in base $b$. Let $D=b-1$. Use the properties established there:

* Every finite input word occurs somewhere in $\mathcal C$.
* There are two paths of equal length and endpoints in $\mathcal C$ with distinct integer outputs.
* On a path infinite to the left, changes of a fixed word to another word of the same length and endpoints preserve the path law between their domains and ranges. The path eventually stays in $\mathcal C$ toward the left.

We show that at some fixed time $i$ the following two requirements are incompatible. For every fixed pair of interchangeable words at position $R$, writing $v,u$ for their changes of input and output, one requires, outside domain mass $o(1)$ as $R\to\infty$,
$$
 z_i'=z_i+b^R(u+iv),\qquad
 \phi(z_i,b^R(u+iv))=0 . \tag{1}
$$
Here $z_i\in G$ is atomless and $\phi$ is the stabilized digit sum difference of [CarryAction](CarryAction.md). The first identity describes how the coordinate changes, and the second asserts preservation of its digit sum in the sense of finite digit changes.

## 1. Choosing the slots

Fix an upper pair of words with the same endpoints and output difference $T\ge4$, by ordering the two outputs and appending the same short continuation if necessary. Call the input difference $\delta$, of either sign or zero. Let $v_0$ be the common terminal vertex of the upper words.

For the lower slot we will need input words containing **any** prescribed string of $L$ digits with a fixed number of digits before and after it. Write $P$ for the period of the component. Its cyclic classes are determined by the length modulo $P$ of a path from a fixed vertex. Every input word occurs starting in every cyclic class. Indeed concatenate copies of the desired word, separated by arbitrary padding so the distance between starting positions is $1$ modulo $P$. A path spelling this entire finite string exists and the first $P$ copies start in all the classes.

Choose an integer $p$ above the path-length threshold from Section 3 of FiniteSelectors. Each desired word can be taken to start in the class reached after $p$ steps from $v_0$ and hence connected to $v_0$ by a prefix of length $p$. Choose $q$ above the same threshold. For this $L$, fix any one terminal vertex in the class reached after $p+L+q$ steps. Each spelling can be continued to it in $q$ steps. This gives, with $W=p+L+q$, a family of lower words with common endpoints and input and output integers
$$
 d_y=a_y b^{L+q}+y b^q+t_y,\qquad x_y\in[0,b^W),
 \qquad 0\le y<b^L ,
$$
where $0\le a_y<b^p$ and $0\le t_y<b^q$. No regularity of these connecting digits or the outputs $x_y$ is used.

Choose the observation time
$$
 i=b^{L+p}.
$$
At that time the $y$ part of the lower input contributes precisely $y$ in units of $b^W$. The upper input difference contributes zero modulo $b^L$ in those same units.

## 2. The digit computation

Put $B=b^L$. We claim that for sufficiently large fixed $L$ and **every** $Z\in G$ outside the exceptional eventually constant strings, the points
$$
 n_y=Z+x_y+i d_y
$$
cannot all satisfy
$$
 \phi(n_y,b^W(T+i\delta))=0 . \tag{2}
$$
Here and below the quotient by $b^j$ of a digit string denotes removal of its $j$ low digits. Write $Z=Z_0+b^W(C+B Z_1)$ with $0\le Z_0<b^W$ and $0\le C<B$. After removing the low $W$ places of $n_y$, the next $L$ places represent
$$
 M_y=(C+y+\epsilon_y)\bmod B,\qquad
 \epsilon_y=\left\lfloor\frac{Z_0+x_y}{b^W}+\frac{t_y}{b^q}\right\rfloor
 \in\{0,1,2\}.
$$
The remaining higher string is
$$
 Z_1+a_y+\kappa_y,\qquad
 \kappa_y=\left\lfloor(C+y+\epsilon_y)/B\right\rfloor .
$$

For any $h$ with $T<b^h$ and $b^h+T<B$, select the unique $y$ in $[0,B)$ with $C+y\equiv b^h-3\bmod B$. Then $M_y=b^h-u$ for some $1\le u\le3$, and $\kappa_y\in\{0,1\}$ since adding $\epsilon_y$ does not cross another $B$-boundary. The shift in (2) leaves the bottom $W$ places unchanged, adds $T$ to $M_y$ without overflow, and adds $b^p\delta$ to the remaining string. The middle contribution is
$$
 s(M_y+T)-s(M_y)=1-Dh+s(T-u)+s(u-1), \qquad s=s_b.
$$
Choose $2b^p+1$ exponents $h$ spaced so far apart that these contributions are distinct for every possible choice of the $u$ values. This is possible by first fixing the spacing larger than the range of the three correction terms divided by $D$ and then taking $L$ large. Two choices have the same $(a_y,\kappa_y)$, so their high contributions are identical. Their complete differences cannot both vanish. This proves the claim. The [integer examples](verify_block_rectangle.py) test this calculation, including negative $\delta$ and cases where some complete differences vanish.

## 3. Forcing the computation on the path

Keep that $L$ and $i$ fixed. Consider the concatenation of the first upper word and the lower word for $y=0$. A prescribed finite path inside $\mathcal C$ can be placed in a longer slot of fixed length $F$, with connectors for any endpoints of a length-$F$ path inside the component, by the path-length argument in FiniteSelectors. Fix one such choice of connectors for each pair of endpoints.

Place the longer slot at position $R$ and let $R$ increase. It lies inside the component with probability tending to one. For some fixed endpoint pair on a subsequence the probability of those endpoints is bounded below. The event with the prescribed concatenation and connectors then has probability bounded below as well, since every word with these endpoints in the slot has equal mass by the replacement property. The number of choices is finite independently of $R$.

On this event exchange just the lower word to each of the $B$ alternatives, followed by the exchange of the upper word. There are only finitely many exchanges. The probability that (1) fails for any of them tends to zero, including those applied after a first substitution, since the partial bijections preserve mass. Thus for large $R$ we may choose a configuration where all of them succeed. All observations are above a common bottom portion of length $R'$ equal to $R$ plus the length of the right connector.

After dropping those $R'$ places, the first identity in (1) says that the resulting strings after the lower substitutions are exactly $Z+x_y+i d_y$ for a single $Z$. Subtract $x_0+i d_0$ from the unmodified quotient to define $Z$. It is almost surely nonexceptional by atomlessness, since exceptional strings are countable and stable under integer shifts. The second identity in (1) applied to the upper exchange gives (2) for every $y$, contrary to Section 2. $\square$
