# The two kinds of forward comparison in base six

Let $s=s_6$, $F(v)=v+s(v)$. Use the phase convention
$$
 v'\le F(v)+c-s(i),\qquad v-i+c-1\equiv 2^i p\pmod5. \tag{1}
$$
The prescribed residue is required at each step, including each fresh entry. A negative output ends a run. Write $A=\{1,4\}$ and $B=\{2,3\}$ for subsets of residues modulo 5. Multiplication by 2 interchanges the two subsets. Negation preserves both. They belong to the same nonzero doubling cycle.

## 1. Small entries

We prove the following bounds. The floor is the maximum value of a fresh entry, allowed at any index.

| Phases | Coefficient | Floor | Peak | Return |
|---|---|---:|---:|---|
|$B$|$c\le1$|40|276|$\le40$ at $6^n$, $n\ge6$|
|$A$|$c\le0$|110|264|$\le110$ at $6^n$, $n\ge6$|
|$A$|$c=1$, strictly below $i$ on all inputs|110|264|$\le110$ at $6^n$, $n\ge3$|

A second phase change comes from advancing the clock by one. The cost $s(i+1)$ is at most $s(i)+1$, so the upper rule at $(p,c)$ is covered at $(p/2,c+1)$ on this later clock. The precise endpoint estimates below use the original clocks.

**A state translation.** To compare a cost increased by $e\ge0$ to the original one, subtract $r=e\bmod5$ from the state. The coefficient in (1) has decreased by $e$, so $F(v+r)\le F(v)+2r$ gives the required upper bound on the translated run, and the phase is correct. For the coefficients at most 1 used here, a state below $r$ cannot cross $r$ without a new start since $F(v)\le2v$. Restoring the state adds at most 4 to a peak or endpoint, and adds nothing for a multiple of 5.

### A short block calculation

Read a block of 36 clocks with $0\le t<36$. The index shift of a whole block leaves $2^i$ unchanged modulo 5. In the table the type specifies the local pair of phases, floor and actual coefficient.

* Type 0 uses phases $2,3$, floor 40 and coefficient $1-q$.
* Type 1 uses phases $1,4$, floor 110 and coefficient $-q$.
* Type 2 uses phases $1,4$, floor 110 and coefficient $-q$. On the line $q=2$ alone also impose $v\le107+t$ at the input.

From an initial ceiling $V$, the two lists give upper outputs at the end of each group of six updates, with the largest output in the adjacent column.

| Type | $q$ | $V$ | First phase | Peak | Second phase | Peak |
|---:|---:|---:|---|---:|---|---:|
|0|0|40|54, 69, 91, 106, 113, 118|122|58, 85, 105, 127, 142, 149|151|
|0|1|210|235, 250, 257, 262, 254, 244|266|229, 246, 256, 248, 243, 245|260|
|0|2|245|256, 261, 263, 268, 260, 245|272|255, 257, 262, 254, 244, 236|266|
|0|3|245|247, 252, 249, 244, 236, 216|258|251, 248, 243, 245, 245, 237|259|
|0|5|245|249, 244, 236, 216, 213, 208|254|243, 245, 245, 237, 217, 209|254|
|1|0|110|151, 179, 223, 216, 215, 218|225|138, 162, 185, 209, 217, 216|223|
|1|1|220|227, 240, 254, 247, 241, 224|254|229, 233, 246, 245, 248, 242|256|
|1|2|245|253, 246, 245, 248, 242, 225|259|255, 254, 247, 241, 224, 218|260|
|1|3|245|254, 247, 241, 224, 218, 211|255|246, 245, 248, 242, 225, 209|256|
|1|9|245|210, 208, 197, 170, 134, 92|238|217, 206, 189, 168, 131, 100|244|
|2|2|110|108, 111, 110, 103, 102, 105|116|110, 109, 102, 101, 104, 103|117|
|2|3|110|109, 102, 101, 104, 103, 106|115|111, 110, 103, 102, 105, 104|116|

Here are the arithmetic details for reading the table. At clock $t$, replace the incoming bound by its maximum with the floor, then use any indicated input restriction. Round down to the residue $t+1-c+2^t p$ and call the result $v$. For this input ceiling take
$$
 \max\{F(v),F(v-5),F(v-10)\}+c-s(t),
$$
omitting negative arguments. This already has the correct output residue. Earlier arguments cannot improve the maximum as $s(y)\le15$ up to 276. Below 216 the last two trials are redundant, since adding 5 there has at most two carries within that range. For example the first six outputs for type 0, $q=0$, phase 2 are $40,45,49,51,54,54$. The table uses only scalar upper bounds on given residues.

**Using type 0.** For the coefficient 1 write $i=36j+t$, $q=s(j)$. After the first block the endpoint is at most 149. For $q\ge2$ an incoming value at most 245 returns at most at 245, using the $q=2$ line or the $q=3$ line and the state translation. At $q=1$, the input is at most 210. Indeed $j$ is a power of six, so either the preceding block is the first one or its cost prefix is a positive multiple of 5, covered by the $q=5$ line. This proves the peak 272. Decreasing the overall coefficient gives 276 by translation.

**Using type 1.** For coefficient zero use the same block division. The first endpoint is at most 218. For $q\ge2$ from 245 the return is at most 229 by translation from the $q=2$ line. At $q=1$ the incoming value is at most 220 since $q\ge3$ on the preceding noninitial block implies return at most 215. This gives peak 260 including the translation used in the blocks, hence 264 for all coefficients at most zero. At clock $5\cdot6^j$ with $j\ge3$ the final prefix is $s(5\cdot6^{j-2}-1)=4+5(j-2)$. Thus for overall coefficient zero the $q=9$ line bounds its output by 100.

For both types the original comparisons return to their respective floors at $6^n$, $n\ge6$. In the last 72 steps the clock sums are at least 19 for 36 steps and at least 20 for the last 36. While present the state loses at least 3 and then at least 4 per step, a total of 252 without a restart. This proves both returns.

**Using type 2.** For the strict comparison the input at clock 108 is below 108. The block beginning there is the type 2 line $q=2$ because $s(3)=3$. The next block uses the $q=3$ line, and the last one before 216 is covered by translating that line by one. Thus $v_{216}\le110$ if present. On every subsequent interval from $6^j$ through the input $6^{j+1}-1$, $j\ge3$, subtract $6^j$ from the clock. The coefficient becomes zero and the phase set is unchanged. The type 1 peak and the return at $5\cdot6^j$ complete the induction.

## 2. Larger floors

For $r\ge2$ put
$$
 a=\begin{cases}8,&2\le r\le7,\\3r,&r\ge8,\end{cases}
 \qquad L=2a+1.
$$
With entry ceiling $6^r$, either $p\in B,c\le1$ or $p\in A,c\le0$ gives peak below $2\cdot6^a$ and return to $6^r$ at each power $6^n$ with $n\ge L$.

Use the pivot $P=6^a$. In the first range the initial $6^6$ steps cannot reach it. All individual increment ceilings $5a+1-s(i)$ there are positive, and
$$
 6^7+(5a+1-15)6^6<P .
$$
Here 15 is the mean digit sum over the first $6^6$ clocks. On later blocks of length $6^6$ the nonnegative excess $z=v-P$ has its coefficient changed by $1-s(q)\le0$ for nonzero clock prefix $q$. Its phase is unchanged. A crossing injects at most $5a=40$, by $F(P-1)=P-1+5a$. The small-entry bounds apply and return the excess to its own floor at each end.

For $r\ge8$ take $r'=\max(2,\lceil\log_6(5a)\rceil)$ and use blocks of length $6^{L'}$, with $L'$ defined at $r'$. Then
$$
 r'<r,\quad 6^r+(5a+1)6^{L'}<P,\qquad 2\cdot6^{a'}<P .
$$
When $r'\le7$ these hold starting at $r=8$, since $L'=17$. Otherwise $r>6^7/15$ and $L'\le6\log_6(15r)+7$ suffices. Apply strong induction to the excess. In either case the final $6^a$ steps before $6^n$ with $n\ge2a+1$ have clock sums at least $5(a+1)$ and state sums at most $5a+1$. This proves the return by strict decrease.

**Late entry.** The same peak applies to $p\in A,c=1$ and $p\in B,c=2$ when entries occur only at $i\ge6^L$. Remove the nonzero prefix on blocks of length $6^L$. The cost drops the coefficient by at least one and each block gives return. This argument is uniform over arbitrarily many fresh entries.

## 3. A lag bound for phase set $A$

For $p\in A,c=1$, suppose all present inputs satisfy $v_i<i$ and entries have size at most $5n$. Then for $n\ge5$ a present endpoint satisfies $v_{6^n}\le2\cdot6^{n-1}$.

For $5\le n\le22$ the third small-entry bound suffices. Use induction for $n\ge23$. Put $Q=6^{n-1}$, $M=Q/6$. On the last $M$ steps before $Q$, subtract $5M$ from position and clock. There is no initial nonnegative excess because of strict lag. A new entry from below has size at most $5(n-2)$, and original fresh entries are below the pivot. The induction hypothesis at $n-2$ gives $v_Q\le 5M+M/3$.

On $i=dQ+t$, $1\le d\le5$, the excess over $Q$ has coefficient $2-d$ and entries at most $5(n-1)$. Set $r=\max(2,\lceil\log_6(5n)\rceil)$. The gap $2M/3$ delays the first crossing until after $6^L$ steps since $(5n+1)6^L<2M/3$. For $r\le7$ this holds at $n=23$ and above, and otherwise use $L\le6\log_6(5n)+7$ with $n>6^7/5$. Late entry on $d=1$ and the nonpositive-coefficient bounds thereafter give $v_{6Q}\le Q+6^r\le2Q$. $\square$
