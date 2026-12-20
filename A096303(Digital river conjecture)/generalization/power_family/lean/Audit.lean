import PowerFamily

namespace FamilyAudit

/-- The mathematical digit-sum specification, independent of a base record. -/
def DigitSum (b : Nat) (d : Nat → Nat) :=
  d 0 = 0 ∧ ∀ q r, r < b → d (b*q+r) = d q + r

def river (d : Nat → Nat) (e x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => river d e x i + d (river d e x i) + e

open PowerFamily

theorem existsDigitSum (a : Nat) (ha : 4≤a) : ∃ d, DigitSum (2^a+1) d :=
  ⟨(radix a ha).s,(radix a ha).s_zero,(radix a ha).digit⟩

theorem unique (R : Radix) {d : Nat → Nat} (hd : DigitSum R.b d) : d=R.s := by
  funext x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x=0
    · subst x; exact hd.1.trans R.s_zero.symm
    have e := hd.2 (x/R.b) (x%R.b) (Nat.mod_lt _ R.pos)
    rw [Nat.div_add_mod,ih (x/R.b) (Nat.div_lt_self (by omega) R.nontriv)] at e
    exact e.trans (R.s_div x).symm

theorem terms (R : Radix) (e x i : Nat) :
    river R.s e x i = Radix.iter (R.T e) i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [river,ih,Radix.iter_add (R.T e) i 1]
    rfl

theorem allDrifts (a : Nat) (ha : 4≤a) (d : Nat → Nat) (hd : DigitSum (2^a+1) d)
    (e x y : Nat) (hx : 0<e ∨ 0<x) (hy : 0<e ∨ 0<y) :
    ∃ i j : Nat, river d e x i = river d e y j := by
  obtain ⟨i,j,t⟩ := statement a ha e x y hx hy
  exact ⟨i,j,by rw [unique (radix a ha) hd,terms,terms,t]⟩

theorem gdrc (a : Nat) (ha : 4≤a) (d : Nat → Nat) (hd : DigitSum (2^a+1) d)
    (x y : Nat) (hx : 0<x) (hy : 0<y) :
    (∃ i j : Nat, river d 0 x i = river d 0 y j) ↔
    (∃ i j : Nat, (2^i*x)%((2^a+1)-1)=(2^j*y)%((2^a+1)-1)) := by
  constructor
  · intro _
    exact ⟨a,a,by rw [Nat.add_sub_cancel,Nat.mul_mod_right,Nat.mul_mod_right]⟩
  intro _
  exact allDrifts a ha d hd 0 x y (.inr hx) (.inr hy)

#print axioms existsDigitSum
#print axioms allDrifts
#print axioms gdrc

end FamilyAudit
