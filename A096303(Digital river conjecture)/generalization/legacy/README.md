# Earlier digital river arguments

For the current classification proofs, start with [SevenMeeting](../notes/base07/SevenMeeting.md) or [DecimalMeeting](../notes/base10/DecimalMeeting.md). The notes below preserve earlier arguments and their original scope. Statements about remaining questions refer to the stage of the investigation at which each note was written.

## Base seven

| Archived file | Why it was moved | What remains useful | Current reference |
|---|---|---|---|
| [Seven](base07/Seven.md) | The proof of the three-class bound used explicit sets of signed states. A shorter argument gave the same bound, and a later proof settled the remaining pair. | The reduction to two adjacent representatives and the signed descent at a fixed pivot. | [SevenHand](../notes/base07/SevenHand.md) for the bound and [SevenMeeting](../notes/base07/SevenMeeting.md) for the two classes. |
| [verify_seven.py](base07/verify_seven.py) | Its finite hypotheses belong to the original three-class argument. | Reproduces the forward, reverse, carry and terminal calculations for [Seven](base07/Seven.md). | [SevenHand](../notes/base07/SevenHand.md) gives the shorter argument. |
| [crosscheck_seven.py](base07/crosscheck_seven.py) | This independent check tests the same historical construction. | Checks the reverse bounds and the carry and seed calculations by a second implementation. | [SevenHand](../notes/base07/SevenHand.md) and [SevenMeeting](../notes/base07/SevenMeeting.md). |

Both scripts use Python assertions. Run them with assertions enabled. They check finite inputs to the archived proof.

## Decimal residues 3 and 6

The earlier induction required an extra upper bound and a starting case. [DecimalThree](../notes/base10/DecimalThree.md) keeps the added unit in the signed recurrence and uses [DecimalSeed](../notes/base10/DecimalSeed.md) to start the induction.

| Archived note | Why it was moved | What remains useful | Current reference |
|---|---|---|---|
| [DecimalDescent](base10/DecimalDescent.md) | The proposed descent assumes $B(k)$ and a starting case. The note leaves both premises unproved. | A conditional reduction to an upper bound for a single coefficient-two comparison. | [DecimalThree](../notes/base10/DecimalThree.md) |
| [DecimalRanges](base10/DecimalRanges.md) | The new induction avoids the split into two possible terminal ranges. | Under its stated entry hypotheses the comparison excludes the middle range independently of $B(k)$. | [DecimalThree](../notes/base10/DecimalThree.md) |
| [DecimalAcceleration](base10/DecimalAcceleration.md) | The coefficient-nine comparison was used to sharpen the upper range in the earlier descent. | A speed-ten estimate relative to $10i+1$, with a bound on the displacement at the end of a block. | [DecimalThree](../notes/base10/DecimalThree.md) |

## Decimal units

The six unit residues modulo 9 originally led to six representatives, then three pairs. The current proof places a carry where all six phases meet. [DecimalPassage](../notes/base10/DecimalPassage.md) gives the ordinary signed row convention and the six first passages. [DecimalTerminal](../notes/base10/DecimalTerminal.md) joins them, and [DecimalMeeting](../notes/base10/DecimalMeeting.md) supplies the incoming paths.

| Archived note | Why it was moved | What remains useful | Current reference |
|---|---|---|---|
| [DecimalUnits](base10/DecimalUnits.md) | The bound of eight classes was sharpened first to five and then to three. | Six explicit representatives $X+j$ with $j$ a unit modulo 9, covering arbitrarily large initial ranges. | [DecimalMeeting](../notes/base10/DecimalMeeting.md) |
| [DecimalPairs](base10/DecimalPairs.md) | The three pairings leave three unit representatives. The current proof joins all six phases directly. | Within each of the pairs $(1,2)$, $(4,8)$ and $(7,5)$ relative to the same $X$, the left start takes exactly one more step to meet. | [DecimalTerminal](../notes/base10/DecimalTerminal.md) and [DecimalMeeting](../notes/base10/DecimalMeeting.md) |
| [UnitSeed](base10/UnitSeed.md) | These starting cases support the six-representative reduction. | Synchronization within each unit phase at $K=9998$ and $K=10^{1111}-2$ on the ordinary clock. | [DecimalPassage](../notes/base10/DecimalPassage.md) |
| [UnitSigned](base10/UnitSigned.md) | The tower induction was used to obtain one representative per phase. | Propagates agreement within a fixed unit phase to unbounded scales. | [DecimalTerminal](../notes/base10/DecimalTerminal.md) |
| [UnitGap](base10/UnitGap.md) | The fixed gap was needed for the second starting scale in [UnitSeed](base10/UnitSeed.md). | Strictly lagging runs with the stated entry bound stay below $10^5$ at every later power of ten. | [UnitForward](../notes/base10/UnitForward.md) and [DecimalPassage](../notes/base10/DecimalPassage.md) |
| [StrideSeed](base10/StrideSeed.md) | These starting cases support the even-clock pairing argument. | Synchronization separately in phases 2, 5 and 8 at two explicit scales. | [DecimalTerminal](../notes/base10/DecimalTerminal.md) |
| [StrideSigned](base10/StrideSigned.md) | The earlier pairing used a second clock that advances by two. The current construction uses the ordinary clock throughout. | Lifts the three even-clock synchronizations to unbounded scales, including the shifted parameter used by [DecimalPairs](base10/DecimalPairs.md). | [DecimalTerminal](../notes/base10/DecimalTerminal.md) |
| [StrideGap](base10/StrideGap.md) | The fixed gap was needed for the even-clock starting cases. | Under the specified lag tests, the bound below $10^5$ persists through 60 even-clock units beyond each power. | [DecimalPassage](../notes/base10/DecimalPassage.md) |

The current references identify where each part of the classification is handled today. Some archived estimates apply to different recurrences and remain useful in their own right.
