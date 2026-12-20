import PowerFamily.Prefix

namespace PowerFamily

/-- Base b = 2^a + 1. -/
def radix (a : Nat) (ha : 4≤a) : Radix :=
  ⟨a,2^a+1,2^a,ha,rfl,rfl⟩

/-- Universal coalescence for every radix one above a power of two,
    from base 17 onwards. Zero starts are permitted for positive drift. -/
theorem statement (a : Nat) (ha : 4≤a) (e x y : Nat)
    (hx : 0<e ∨ 0<x) (hy : 0<e ∨ 0<y) :
    ∃ i j : Nat, Radix.iter ((radix a ha).T e) i x =
      Radix.iter ((radix a ha).T e) j y :=
  (radix a ha).claim e x y hx hy

theorem pairwise (a : Nat) (ha : 4≤a) (x y : Nat) (hx : 0<x) (hy : 0<y) :
    ∃ i j : Nat, Radix.iter (radix a ha).F i x = Radix.iter (radix a ha).F j y :=
  statement a ha 0 x y (.inr hx) (.inr hy)

end PowerFamily
