import Classification.Six.Signed.SecondWord
import Classification.Six.Signed.Pivots
import Classification.Six.Signed.Base

namespace Classification.Six.Signed

private theorem space {k K : Nat} (hk : 259≤k) (big : 6^k≤K+2) :
    11*6^k<6^(K/10-1) := by
  have : 300*k+600<6^k := Reverse.growth R _ (by omega)
  have bound : 6^(2+k)≤6^(K/10-1) :=
    R.pow_mono (by omega : 2+k≤K/10-1)
  rw [Nat.pow_add] at bound
  omega

private theorem width {k : Nat} (hk : 259≤k) : 5*k+k/2≤W (5*k-1) := by
  let n := (5*k-1)/25
  have : 300*n+600<6^n := Reverse.growth R _ (by unfold n;omega)
  change _≤6^n
  unfold n at *
  omega

private theorem start {k : Nat} (hk : 259≤k)
    (rev : R.Rev 1 (5*k) (6^11) false)
    (word : ∀ {y}, Frame (6^k-2) 0 (1*6^k) (6^11) (2*6^k) y → Entry k 1 y)
    (prev : Same (5*k-1) 0 0 1) : Same (6^k-2) 0 0 1 := by
  have : 300*k+600<6^k := Reverse.growth R _ (by omega)
  have room := space hk (by omega : 6^k≤6^k-2+2)
  have mod := power k
  apply descent (d:=1) (V:=6^11) (B:=2*6^k) hk (by decide) (by decide) (by omega)
    (by omega) (by omega) (by omega) (Nat.lt_of_le_of_lt (by omega) room)
    (R.pow_mono (by omega : 11≤(5*k-1)/25)) _ word prev
  intro t u a b h p
  rw [Nat.one_mul]
  exact highPower (by omega) rev h p

set_option exponentiation.threshold 259 in
theorem anchorSync : Same (5*anchor-1) 0 0 1 := by
  have eq : 5*anchor-1=6^259-2 := by decide +kernel
  rw [eq]
  exact start (by decide : 259≤259) pivotSeed seedWord base

def Admissible (k : Nat) :=
  259≤k ∧ Same (5*k-1) 0 0 1 ∧ R.Rev 5 (5*k+60) (5*k+k/2) false

theorem grow {k K e : Nat} (good : Admissible k)
    (par : (K=5*6^k-1 ∧ e=0) ∨ (K=5*6^k+55 ∧ e=1)) :
    Same K e 0 1 := by
  obtain ⟨hk,prev,rev⟩ := good
  have : 300*k+600<6^k := Reverse.growth R _ (by omega)
  apply descent (d:=5) (B:=11*6^k) hk (by decide) (by omega) (by omega) (by omega)
    (by omega) (by omega) (space hk (by omega)) (width hk) _ (fun {_} g => secondWord hk par g) prev
  intro t u a b h p
  exact highFive (by omega) rev h p

theorem unbounded (L : Nat) : ∃ k≥L, anchor≤k ∧ Admissible k := by
  have first : 259≤anchor := by unfold anchor;decide +kernel
  induction L with
  | zero => exact ⟨anchor,by omega,by omega,first,anchorSync,anchorBound⟩
  | succ L ih =>
    obtain ⟨k,lo,hi,ok⟩ := ih
    have : k<6^k := R.grows _
    exact ⟨6^k,by omega,by omega,by omega,grow ok (.inl ⟨rfl,rfl⟩),largeBound hi⟩

theorem closingLaw : Closing := by
  intro L
  obtain ⟨k,lo,_,ok⟩ := unbounded L
  refine ⟨k,lo,grow ok (.inr ⟨by omega,rfl⟩)⟩

end Classification.Six.Signed
