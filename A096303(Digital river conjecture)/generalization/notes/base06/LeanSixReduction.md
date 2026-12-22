# Reducing the nonzero base-six cycle to two residues

Let $s=s_6$, $F(x)=x+s(x)$ and $T_e(x)=F(x)+e$. Put
$A=\{1,4\}$ and $B=\{2,3\}$ modulo five. Doubling interchanges these two sets.

**Theorem** ([Sort.reduction](../../classification/lean/Classification/Six/Sort/Reduction.lean)).
There is a constant $L$ such that whenever $m\ge L$, $e,n\ge0$ and
$e+n+100\le m$, one can choose a common prefix $N$ with
$$
 d=6^m-5m-4=e+s(N),\qquad \ell=6^m+1+2(m+1)
$$
such that every $0\le x\le n$ with $5\nmid x+e$ visits a point
$$
 N6^\ell+u,\qquad 0\le u\le6(m+1),\qquad u+d\bmod5\in A .
$$
The visit time and the offset can depend on $x$. In particular, the reduction
does not assert that only two individual offsets occur.

If for arbitrarily large $m$ all the indicated offsets under $T_d$ have a common
visit below $6^\ell$, then for every fixed $e$ two permitted starts meet
if and only if their shifted starts agree on divisibility by five.
This is the [conditional criterion](../../classification/lean/Classification/Six/Sort/Result.lean).
The proof uses the zero-cycle theorem and the fact that the entire suffix up to
that visit lies below the next carry.

## Upper comparisons

For $a=1,2$ let the comparison phase set be $A,B$, respectively.
Use an increasing clock $i$, with
$$
 v'+s(i)+b\le F(v)+c,\qquad
 v-i+c-b-1\equiv2^i p\pmod5 .
$$
Here $b\ge0$ is an extra cost. All inputs and outputs are nonnegative.
The phase condition includes the doubling relation at every step. A floor $H$
allows a fresh start up to $H$ at any clock.

The following [kernel checks](../../classification/lean/Classification/Six/Scan.lean)
run for $6^4=1296$ steps with $b=0$. The last two columns give the peak and
last raw output for each initial phase. The lag row requires $v_i<i$ on every input.

| Set | Coefficient | Floor | First phase in set | Second phase in set |
|---|---:|---:|---:|---:|
| $A$ | 0 | 110 | $(254,93)$ | $(260,91)$ |
| $B$ | 1 | 60 | $(272,43)$ | $(266,49)$ |
| $A$ with lag | 1 | 110 | $(254,92)$ | $(260,100)$ |

The kernel takes the last five representatives in the required residue,
which suffice because $s(v)\le20$ on the checked range.
The [separate calculation](verify_six_forward.py) instead uses exact maxima on
each residue class up to every ceiling.
In the first two rows subtracting $b\bmod5$ from positions reduces the extra cost,
using $s(x+r)\le s(x)+r$ for $0\le r\le4$.
States below the translation cannot enter its nonnegative excess from below.
Thus the peak is at most 276, and both endpoint bounds allow restoration of the floor.

For either of the first two rows and any $r\ge2$ set
$$
 a(r)=\begin{cases}
 6 & 2\le r\le4,\\
 \max(7,r+1)&5\le r\le11,\\
 r+6&r\ge12.
 \end{cases}
$$
From floor $6^r$ the [inductive bound](../../classification/lean/Classification/Six/Floors.lean)
gives peak at most $2\cdot6^{a(r)}$ and a return to $6^r$ at each
$6^n$ with $n\ge2a(r)+1$.
In particular the peak bound for $r\ge12$ is linear in the floor.

To see this, put the pivot at $6^{a(r)}$. Before reaching it each step gains
at most $5a(r)+1$. For $r\le11$ use the initial word of length 1296.
For $r\ge12$ use an initial word of length $6^{2a(t)+1}$ with $t=4$ for
$r<40$ and $t=\lfloor r/4\rfloor$ otherwise. The initial floor plus the
increment bound over this word is strictly below the pivot.
On each later word the nonzero clock prefix pays for the pivot digit,
so the previous estimate applies to the excess. Subadditivity handles carries.
The last twice-pivot many clocks have strictly negative drift at the allowed heights
by complementation. This restores the floor. A start delayed until
$6^{2a(r)+1}$ permits one extra coefficient unit, since the first prefix already pays it.

## Lag and separation

For $n\ge4$ a strictly lagging coefficient-one path in $A$ with floor $5n+20$
ends at most at $6^n/3$ at clock $6^n$.
The [lag proof](../../classification/lean/Classification/Six/Lag.lean) uses the
last row of the table for $n\le18$, then removes nonzero clock prefixes.
For larger $n$ let $M=6^{n-2}$. In the last sixth before $6M$ remove $5M$
from the clock and position. The translated excess starts below the pivot
or enters small, so induction gives height at most $5M+M/3$ at $6M$.
This gap delays crossing $6M$ until the later clock prefixes pay for the excess.
The [delayed bound](../../classification/lean/Classification/Six/Late.lean)
gives a final height strictly below $12M$.

Write $h=m+1$, $P=6^h$, $Q=P/6$, $K=5h$ and $D=P-K-2$.
Under local drift $P-K+2$, start at an offset at most $P+K+3$.
The [first separation theorem](../../classification/lean/Classification/Six/Front.lean)
asserts that every visit to $P^2+v$ with $v\bmod5\in\{0,2\}$ satisfies
$v\le6h$ or $v\ge Q$. Indeed at $iP+u$ with $u<3Q$ either the remainder
is controlled by a reverse ceiling or $3Q-1-u$ is on a coefficient-one
comparison below $3Q$. A checkpoint before clock $Q$ would force
an exit through $3Q$ by the [aligned lower theorem](LeanSixExit.md).
Strict lag in the other case and the delayed estimate put the distance
strictly below $2Q$ at $P$. This yields the required lower bound on $v$.

## Sorting and transport

Take $N$ to consist of $d-e$ base-six ones, define $W=N6^{Q-1}-1$,
and put $V=6W+3$. At width $P^2$ the prefixes $6V-2,6V-1,6V$
give respective local drifts $D+3,D+4,D$. The
[placement](../../classification/lean/Classification/Six/Sort/Place.lean)
and the first crossing put all relevant inputs inside the separating range above.
For $0\le j<18$ the local drift at $6V+j$ is $D+s(j)$.

For $j=0,1$ the comparison coefficients are $c=2,1$.
Write the local position as $(i+1)P-1-w$ and take tentative height
$$
 w'=\begin{cases}
 F(w)+c-s(i),&w\ge0,\\
 w+K+c-s(-1-w)-s(i+1),&w<0 .
 \end{cases}
$$
When $w'\ge P$ subtract $P$ and keep $i$, interchanging the two phase sets.
Otherwise advance $i$ by one. In both cases the physical orbit takes one step.
The comparison phase set is read from $2^{-i}(w-i+c-1)$.
The reverse estimate keeps the negative distance $-1-w$ at most $6h$,
and the [last row](../../classification/lean/Classification/Six/Sort/Move.lean)
transfers to the next block even when a signed coordinate has already crossed the boundary.

At coefficient two every entry forces a first repeat. If it gives class $A$,
a further repeat must be late and hence gives a small class-$B$ state through the end.
If the first repeat gives $B$, the separating range applies.
From the large-offset side the repeat is late.
From the small-offset side it occurs by input one, so the aligned lower theorem
forces another repeat into $A$. Consequently any class-$B$ state at the end
is small. The [coefficient-one block](../../classification/lean/Classification/Six/Sort/Calm.lean)
preserves a small class-$B$ state and forces a repeat from any class-$A$ start,
again giving a small class-$B$ state.

For $2\le j<18$ the coefficient is $2-s(j)\le1$.
The class-$B$ comparisons obey the bounded case, so the remaining rows need no repeats.
On the [final rows](../../classification/lean/Classification/Six/Sort/End.lean)
the cost forces $w+i+1\le P$. Equality at the last row would require coefficient
one and violate the phase condition. Thus $w<0$ at $i=P-1$ and the next
physical offset is $-1-w\in[0,6h]$.
The [transport lemma](../../classification/lean/Classification/Six/Sort/Transport.lean)
carries this conclusion through the remaining prefixes. The last boundary is
$(6V+18)P^2=N6^\ell$ and its shifted residue lies in $A$.
This proves the reduction.

The outstanding local visit is the subject of the
[base-six meeting argument](SixMeeting.md). The proof above does not assume
a synchronization theorem for the outer parameter.
