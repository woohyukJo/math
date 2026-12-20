import ZeroCycle

namespace CycleAudit

/-- The mathematical digit-sum specification, independent of a base record. -/
def DigitSum (b : Nat) (d : Nat → Nat) :=
  d 0 = 0 ∧ ∀ q r, r < b → d (b*q+r) = d q + r

def river (d : Nat → Nat) (e x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => river d e x i + d (river d e x i) + e

open ZeroCycle

theorem existsDigitSum (a : Nat) (ha : 17≤a) : ∃ d, DigitSum a d :=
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

theorem allDrifts (b : Nat) (hb : 17≤b) (d : Nat → Nat) (hd : DigitSum b d)
    (e a m x y : Nat) (factor : b-1=2^a*m)
    (hx : 0<e ∨ 0<x) (hy : 0<e ∨ 0<y) (px : m ∣ x+e) (py : m ∣ y+e) :
    ∃ i j : Nat, river d e x i = river d e y j := by
  obtain ⟨i,j,t⟩ := statement b hb e a m x y factor hx hy px py
  exact ⟨i,j,by rw [unique (radix b hb) hd,terms,terms,t]⟩

theorem zeroClass (b : Nat) (hb : 17≤b) (d : Nat → Nat) (hd : DigitSum b d)
    (e x y : Nat) (hx : 0<x+e) (hy : 0<y+e) (px : b-1 ∣ x+e) (py : b-1 ∣ y+e) :
    ∃ i j : Nat, river d e x i = river d e y j :=
  allDrifts b hb d hd e 0 (b-1) x y (by simp) (by omega) (by omega) px py

#print axioms existsDigitSum
#print axioms allDrifts
#print axioms zeroClass
end CycleAudit

namespace CycleAudit
theorem uniqueShort (R : ZeroCycle.Short.Radix) {d : Nat → Nat} (hd : DigitSum R.b d) : d=R.s := by
  funext x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x=0
    · subst x; exact hd.1.trans R.s_zero.symm
    have e := hd.2 (x/R.b) (x%R.b) (Nat.mod_lt _ R.pos)
    rw [Nat.div_add_mod,ih (x/R.b) (Nat.div_lt_self (by omega) R.nontriv)] at e
    exact e.trans (R.s_div x).symm

theorem termsShort (R : ZeroCycle.Short.Radix) (e x i : Nat) :
    river R.s e x i = ZeroCycle.Short.Radix.iter (R.T e) i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [river,ih,ZeroCycle.Short.Radix.iter_add (R.T e) i 1]
    rfl

/-- Uniform interface for all radices at least six. -/
theorem uniform (b : Nat) (hb : 6≤b) (d : Nat → Nat) (hd : DigitSum b d)
    (e a m x y : Nat) (factor : b-1=2^a*m)
    (hx : 0<e ∨ 0<x) (hy : 0<e ∨ 0<y) (px : m ∣ x+e) (py : m ∣ y+e) :
    ∃ i j : Nat, river d e x i = river d e y j := by
  by_cases hi : 17≤b
  · exact allDrifts b hi d hd e a m x y factor hx hy px py
  have ub : b≤16 := by omega
  obtain ⟨i,j,t⟩ := ZeroCycle.Short.statement b hb ub e a m x y factor hx hy px py
  exact ⟨i,j,by rw [uniqueShort (ZeroCycle.Short.radix b hb ub) hd,termsShort,termsShort,t]⟩

#print axioms uniform
end CycleAudit
