# Lean proof of the two octal terminal mergers

The terminal implication in [EightTerminal](EightTerminal.md), Sections 1–3, and existence of the placements needed in Section 4 are verified. The signature hypotheses are still needed. The auxiliary experiment with 250 consecutive starts plays no role in the Lean implication.

## A sufficient hit

Fix the final comparison coefficient $a=1$ or $2$ and use $P=8^h$, $H=7h$. It suffices to hit one of the positions
$$
 (P-t)P-1-w
$$
with the corresponding pair $(t,w)$ in the table. The hit can occur after any number of steps. The [general terminal argument](../../classification/lean/Classification/Terminal.lean) uses an ordinary orbit up to that point. Its next step is to row $P-t+1$ with offset $y=H-a-1-w-s(w)-s(t)$. The step when $m+1$ rows remain replaces $y$ by $z$ with $z+a+s(m)=y+s(y)$. For the last of these steps the destination is in the next block. Each input offset is certified to lie below $P$. This proves first passage and allows the effective drift to change at precisely that boundary.

| $a$ | $(t,w)$ | Initial low digit field | Further steps after the carry | Common offset from $X$ |
|---|---|---:|---:|---|
| 1 | $(39,5)$ | 125 | 8 | $3W+622$ |
| 1 | $(44,7)$ | 123 | 3 | $3W+622$ |
| 1 | $(47,3)$ | 128 | 1 | $3W+622$ |
| 2 | $(378,5)$ | 257 | 26 | $21W+10298$ |
| 2 | $(405,12)$ | 251 | 7 | $21W+10298$ |
| 2 | $(416,2)$ | 267 | 0 | $21W+10298$ |

## The finite computation and its scope

[OctalCheck](../../classification/lean/Classification/OctalCheck.lean) evaluates the six residual calculations in the kernel. It stores $x+2100$ in place of the signed high coordinate $x$, checks both field bounds and checks that each natural subtraction is exact. The five-place digit sum is used only on arguments below $8^5$. [OctalScale](../../classification/lean/Classification/OctalScale.lean) proves the digit identity for every accepted pair of fields. In its notation $L=X-2100W$ and $q=C-1$. Thus the represented natural number is $L+(x+2100)W+z$. The parameter called $n$ in the Lean structure counts just the places between the prefix and the low field. It is the exponent $n-l$ in EightTerminal.

[OctalMerge](../../classification/lean/Classification/OctalMerge.lean) proves the correctness of the bounded checker by induction both before and after the carry. The theorems `mergeFirst` and `mergeSecond` turn the hits into the final part of a four-block path, with a target independent of the input. [OctalPlacement](../../classification/lean/Classification/OctalPlacement.lean) constructs a scale for every $l\ge\max(5,e)$ by realizing the prescribed sum with a string of ones. Its last digit is nonzero and its length need not be minimal.

## What remains

[Octal](../../classification/lean/Classification/Octal.lean) gives the reduction `fromMarks`. For a sufficiently large scale, start in the full input interval $[0,P+H]$ with the specified label. Follow the three preceding blocks, allowing every first passage from [LeanClock](../all_bases/common/LeanClock.md). The required assertion is that the resulting start in the last block hits at least one of the three positions above. There are two such assertions.

* For the physical label $(3,6,5)$ the coefficients are $4,3,2,1$. The remaining argument is in [EightCycle](EightCycle.md) and its dependencies.
* For $(1,2,4)$ the coefficients are $5,4,3,2$. The remaining argument is in [EightMeeting](EightMeeting.md) and its dependencies.

The statements quantify over local paths and scales. Neither requires a global starting point or an external drift. Together they imply the exact classification at **every** drift by the common lifting theorem.
