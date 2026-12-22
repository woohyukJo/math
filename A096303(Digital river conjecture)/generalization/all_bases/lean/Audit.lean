import Classification

namespace Audit

/-- Characterize the weight by appending one digit, with no division in the specification. -/
def DigitSum (b : Nat) (s : Nat → Nat) :=
  s 0=0 ∧ ∀ n r, r<b → s (b*n+r)=s n+r

def orbit (s : Nat → Nat) (d : Nat) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => orbit s d n (x+s x+d)

theorem existsDigits (b : Nat) (hb : 2≤b) : DigitSum b (Classification.digits b) := by
  refine ⟨Classification.digits_zero _,?_⟩
  intro n r hr
  rw [Classification.digits_eq hb,Nat.mul_add_div (by omega : 0<b),
    Nat.div_eq_of_lt hr,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]

theorem unique (b : Nat) (hb : 2≤b) (s : Nat → Nat) (hs : DigitSum b s) :
    Classification.digits b=s := by
  apply Classification.digits_unique hb hs.1
  intro n
  have t := hs.2 (n/b) (n%b) (Nat.mod_lt _ (by omega))
  rwa [Nat.div_add_mod] at t

theorem last (s : Nat → Nat) (d n x : Nat) :
    orbit s d (n+1) x=orbit s d n x+s (orbit s d n x)+d := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (x+s x+d)

theorem terms (b : Nat) (hb : 2≤b) (s : Nat → Nat) (hs : DigitSum b s) (d x i : Nat) :
    orbit s d i x=Classification.term b d x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [last,ih,Classification.term,Classification.step,unique b hb s hs]

theorem classification (b : Nat) (hb : 2≤b) (d : Nat) (s : Nat → Nat) (hs : DigitSum b s) :
    (∀ x y : Nat, 0<x+d → 0<y+d → ∃ i j, orbit s d i x=orbit s d j y) ↔
    ∃ a : Nat, b=2^a+1 := by
  simp only [terms b hb s hs]
  rw [← Classification.classification b hb d]
  have e (x : Nat) : 0<x+d ↔ Classification.Permitted d x := by
    unfold Classification.Permitted;omega
  simp only [e,Classification.Universal,Classification.Meet]

theorem quaternary (d x y : Nat) (s : Nat → Nat) (hs : DigitSum 4 s)
    (hx : 0<x+d) (hy : 0<y+d) :
    (∃ i j, orbit s d i x=orbit s d j y) ↔ (3 ∣ x+d ↔ 3 ∣ y+d) := by
  simp only [terms 4 (by decide) s hs,Nat.dvd_iff_mod_eq_zero]
  exact Classification.base4 _ _ _ (by unfold Classification.Permitted;omega)
    (by unfold Classification.Permitted;omega)

#print axioms existsDigits
#print axioms classification
#print axioms quaternary
end Audit

namespace Audit

theorem zeroCycle (b : Nat) (hb : 2≤b) (s : Nat → Nat) (hs : DigitSum b s)
    (d a m x y : Nat) (factor : b-1=2^a*m) (odd : m%2=1)
    (hx : 0<x+d) (hy : 0<y+d) (px : m ∣ x+d) :
    (∃ i j, orbit s d i x=orbit s d j y) ↔ m ∣ y+d := by
  simp only [terms b hb s hs]
  exact Classification.oddClass b hb d a m x y factor odd
    (by unfold Classification.Permitted;omega) (by unfold Classification.Permitted;omega) px

#print axioms zeroCycle
end Audit

namespace Audit

/-- The octal criterion with no reference to the internal phase labels. -/
theorem octal (e x y : Nat) (s : Nat → Nat) (hs : DigitSum 8 s)
    (hx : 0<x+e) (hy : 0<y+e) :
    (∃ i j, orbit s e i x=orbit s e j y) ↔
      ((y+e)%7=(x+e)%7 ∨ (y+e)%7=(2*(x+e))%7 ∨ (y+e)%7=(4*(x+e))%7) := by
  have residues : ∀ u v : Fin 7,
      Classification.octLabel u.val=Classification.octLabel v.val ↔
      v.val=u.val ∨ v.val=(2*u.val)%7 ∨ v.val=(4*u.val)%7 := by decide
  simp only [terms 8 (by decide) s hs]
  have a := Classification.octalIff (e:=e) (x:=x) (y:=y)
    (by unfold Classification.Permitted;omega) (by unfold Classification.Permitted;omega)
  have r := residues ⟨(x+e)%7,Nat.mod_lt _ (by decide)⟩ ⟨(y+e)%7,Nat.mod_lt _ (by decide)⟩
  simpa only [Nat.mul_mod_mod] using a.trans r

#print axioms octal
end Audit

namespace Audit

theorem decimalUnits (e x y : Nat) (s : Nat → Nat) (hs : DigitSum 10 s)
    (hx : ¬3 ∣ x+e) :
    (∃ i j, orbit s e i x=orbit s e j y) ↔ ¬3 ∣ y+e := by
  simp only [terms 10 (by decide) s hs]
  exact Classification.decimalUnitIff hx

#print axioms decimalUnits
end Audit

namespace Audit

/-- The full decimal theorem in terms of the independent orbit recursion. -/
theorem decimal (e x y : Nat) (s : Nat → Nat) (hs : DigitSum 10 s)
    (hx : 0<x+e) (hy : 0<y+e) :
    (∃ i j, orbit s e i x=orbit s e j y) ↔ Nat.gcd (x+e) 9=Nat.gcd (y+e) 9 := by
  simp only [terms 10 (by decide) s hs]
  exact Classification.decimalIff (by unfold Classification.Permitted;omega)
    (by unfold Classification.Permitted;omega)

#print axioms decimal
end Audit

namespace Audit

/-- Independent base-six statement using only the digit recurrence,
    nonnegative inputs, and two possibly different iteration counts. -/
theorem senary (e x y : Nat) (s : Nat → Nat) (hs : DigitSum 6 s)
    (hx : 0<x+e) (hy : 0<y+e) :
    (∃ i j, orbit s e i x=orbit s e j y) ↔ (5 ∣ x+e ↔ 5 ∣ y+e) := by
  simp only [terms 6 (by decide) s hs]
  exact Classification.senaryIff (by unfold Classification.Permitted;omega)
    (by unfold Classification.Permitted;omega)

#print axioms senary
end Audit

namespace Audit

theorem septenary (e x y : Nat) (s : Nat → Nat) (hs : DigitSum 7 s)
    (hx : 0<x+e) (hy : 0<y+e) :
    (∃ i j, orbit s e i x=orbit s e j y) ↔ (3 ∣ x+e ↔ 3 ∣ y+e) := by
  simp only [terms 7 (by decide) s hs]
  exact Classification.septenaryIff (by unfold Classification.Permitted;omega)
    (by unfold Classification.Permitted;omega)

/-- The orbit and doubling witnesses are independent pairs of natural
    numbers. Any factorization removing a power of two is allowed. -/
theorem throughTen (b : Nat) (hb : 2≤b) (top : b≤10)
    (s : Nat → Nat) (hs : DigitSum b s) (e a m x y : Nat)
    (factor : b-1=2^a*m) (hx : 0<x+e) (hy : 0<y+e) :
    (∃ i j, orbit s e i x=orbit s e j y) ↔
      ∃ i j : Nat, (2^i*(x+e))%m=(2^j*(y+e))%m := by
  simp only [terms b hb s hs]
  exact Classification.throughTen hb top e factor x y
    (by unfold Classification.Permitted;omega) (by unfold Classification.Permitted;omega)

#print axioms septenary
#print axioms throughTen
end Audit
