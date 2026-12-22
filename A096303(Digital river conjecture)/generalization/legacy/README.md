# Earlier digital river arguments

For the current classification proofs, start with [SevenMeeting](../base07/notes/SevenMeeting.md) or [DecimalMeeting](../base10/notes/DecimalMeeting.md). The notes below preserve earlier arguments and their original scope. Statements about remaining questions refer to the stage of the investigation at which each note was written.

## Base seven

| Archived file | Why it was moved | What remains useful | Current reference |
|---|---|---|---|
| [Seven](base07/Seven.md) | The proof of the three-class bound used explicit sets of signed states. A shorter argument gave the same bound, and a later proof settled the remaining pair. | The reduction to two adjacent representatives and the signed descent at a fixed pivot. | [SevenHand](../base07/notes/SevenHand.md) for the bound and [SevenMeeting](../base07/notes/SevenMeeting.md) for the two classes. |
| [verify_seven.py](base07/verify_seven.py) | Its finite hypotheses belong to the original three-class argument. | Reproduces the forward, reverse, carry and terminal calculations for [Seven](base07/Seven.md). | [SevenHand](../base07/notes/SevenHand.md) gives the shorter argument. |
| [crosscheck_seven.py](base07/crosscheck_seven.py) | This independent check tests the same historical construction. | Checks the reverse bounds and the carry and seed calculations by a second implementation. | [SevenHand](../base07/notes/SevenHand.md) and [SevenMeeting](../base07/notes/SevenMeeting.md). |

Both scripts use Python assertions. Run them with assertions enabled. They check finite inputs to the archived proof.

## Decimal residues 3 and 6

The earlier induction required an extra upper bound and a starting case. [DecimalThree](../base10/notes/DecimalThree.md) keeps the added unit in the signed recurrence and uses [DecimalSeed](../base10/notes/DecimalSeed.md) to start the induction.

| Archived note | Why it was moved | What remains useful | Current reference |
|---|---|---|---|
| [DecimalDescent](base10/DecimalDescent.md) | The proposed descent assumes $B(k)$ and a starting case. The note leaves both premises unproved. | A conditional reduction to an upper bound for a single coefficient-two comparison. | [DecimalThree](../base10/notes/DecimalThree.md) |
| [DecimalRanges](base10/DecimalRanges.md) | The new induction avoids the split into two possible terminal ranges. | Under its stated entry hypotheses the comparison excludes the middle range independently of $B(k)$. | [DecimalThree](../base10/notes/DecimalThree.md) |
| [DecimalAcceleration](base10/DecimalAcceleration.md) | The coefficient-nine comparison was used to sharpen the upper range in the earlier descent. | A speed-ten estimate relative to $10i+1$, with a bound on the displacement at the end of a block. | [DecimalThree](../base10/notes/DecimalThree.md) |

## Decimal units

The six unit residues modulo 9 originally led to six representatives, then three pairs. The current proof places a carry where all six phases meet. [DecimalPassage](../base10/notes/DecimalPassage.md) gives the ordinary signed row convention and the six first passages. [DecimalTerminal](../base10/notes/DecimalTerminal.md) joins them, and [DecimalMeeting](../base10/notes/DecimalMeeting.md) supplies the incoming paths.

| Archived note | Why it was moved | What remains useful | Current reference |
|---|---|---|---|
| [DecimalUnits](base10/DecimalUnits.md) | The bound of eight classes was sharpened first to five and then to three. | Six explicit representatives $X+j$ with $j$ a unit modulo 9, covering arbitrarily large initial ranges. | [DecimalMeeting](../base10/notes/DecimalMeeting.md) |
| [DecimalPairs](base10/DecimalPairs.md) | The three pairings leave three unit representatives. The current proof joins all six phases directly. | Within each of the pairs $(1,2)$, $(4,8)$ and $(7,5)$ relative to the same $X$, the left start takes exactly one more step to meet. | [DecimalTerminal](../base10/notes/DecimalTerminal.md) and [DecimalMeeting](../base10/notes/DecimalMeeting.md) |
| [UnitSeed](base10/UnitSeed.md) | These starting cases support the six-representative reduction. | Synchronization within each unit phase at $K=9998$ and $K=10^{1111}-2$ on the ordinary clock. | [DecimalPassage](../base10/notes/DecimalPassage.md) |
| [UnitSigned](base10/UnitSigned.md) | The tower induction was used to obtain one representative per phase. | Propagates agreement within a fixed unit phase to unbounded scales. | [DecimalTerminal](../base10/notes/DecimalTerminal.md) |
| [UnitGap](base10/UnitGap.md) | The fixed gap was needed for the second starting scale in [UnitSeed](base10/UnitSeed.md). | Strictly lagging runs with the stated entry bound stay below $10^5$ at every later power of ten. | [UnitForward](../base10/notes/UnitForward.md) and [DecimalPassage](../base10/notes/DecimalPassage.md) |
| [StrideSeed](base10/StrideSeed.md) | These starting cases support the even-clock pairing argument. | Synchronization separately in phases 2, 5 and 8 at two explicit scales. | [DecimalTerminal](../base10/notes/DecimalTerminal.md) |
| [StrideSigned](base10/StrideSigned.md) | The earlier pairing used a second clock that advances by two. The current construction uses the ordinary clock throughout. | Lifts the three even-clock synchronizations to unbounded scales, including the shifted parameter used by [DecimalPairs](base10/DecimalPairs.md). | [DecimalTerminal](../base10/notes/DecimalTerminal.md) |
| [StrideGap](base10/StrideGap.md) | The fixed gap was needed for the even-clock starting cases. | Under the specified lag tests, the bound below $10^5$ persists through 60 even-clock units beyond each power. | [DecimalPassage](../base10/notes/DecimalPassage.md) |

The current references identify where each part of the classification is handled today. Some archived estimates apply to different recurrences and remain useful in their own right.
