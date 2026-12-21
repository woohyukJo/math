import Classification.Cubic.Certified
import Classification.Cubic.Route
import Classification.Third.Split
import Classification.Three

namespace Classification

theorem Octal.cubicWindow {h i j x y : Nat} (hh : 88≤h)
    (small : x≤5*8^(h-3)+8^(h-17)) (tag : Octal.Envelope.Tagged 1 3 0 i x)
    (path : Octal.Ascend.Path 3 i x j y) (stop : j≤8193*8^(h-5)) :
    y≤3986*8^(h-4)+8^(h-21) :=
  Octal.Cubic.window Octal.Cubic.certified hh small tag path stop

theorem Octal.cubicDelay {h : Nat} (hh : 88≤h) : Octal.GateBound.ThirdDelay h :=
  Octal.Cubic.delay Octal.Cubic.certified hh

/-- The generalized digital river conjecture in base eight, at every drift. -/
theorem octal (e : Nat) : ExactCycles 8 7 e :=
  Octal.Third.classification ⟨88,fun _ h => Octal.cubicDelay h⟩ e

theorem octalIff {e x y : Nat} (hx : Permitted e x) (hy : Permitted e y) :
    Meet 8 e x y ↔ octLabel ((x+e)%7)=octLabel ((y+e)%7) :=
  (octal e x y hx hy).trans (table8.cycle (by decide) _ _)

/-- All three phases of the second nonzero residue cycle meet. -/
theorem octalThree (e : Nat) : OneLabel 8 e 7 octLabel 3 :=
  fun _ _ hx hy a b => (octalIff hx hy).mpr (a.trans b.symm)

theorem octalCount (e : Nat) : ExactlyThree 8 e :=
  octalCountOfCycles (octal e)

end Classification
