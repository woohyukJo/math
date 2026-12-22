import Classification.OctalClockCost

namespace Classification.Octal.Cost
open Envelope

variable {a k x y i j l : Nat} {f : Nat → Nat}

/-- The full possible increment, even when the actual one is
    smaller, is in the jump class prescribed by the physical label. -/
theorem jumpClass (ha : a=1 ∨ a=2) (tag : Tagged a a 0 i x)
    (eq : O.s i+l=O.s x+a) : jump a l=true := by
  have := residue x
  have := residue i
  have r : (phase a 0 i x+l%7)%7=1 := by
    unfold phase
    rw [Nat.mod_add_mod,Nat.add_mod_mod]
    omega
  unfold Tagged octLabel at tag
  have le : phase a 0 i x<7 := Nat.mod_lt _ (by decide)
  generalize phase a 0 i x = q at tag r le
  clear eq
  unfold jump
  rcases ha with rfl|rfl <;>
    simp only [if_true,if_false,show ¬(2:Nat)=1 by decide,beq_iff_eq,Bool.or_eq_true] at tag ⊢ <;>
    split at tag <;> first | omega | (split at tag <;> omega)

theorem exchange (v : Valid a k f)
    (hx : x<y) (hy : y<8^k) (ti : i<8^k)
    (eq : O.s x+a=O.s i+l) (step : y≤x+l) (ok : jump a l=true) :
    22^a*f y≤22^a*f x+25^a*price k (O.s i) := by
  have h := v.step hx hy step ok
  have e := priceStep (O.lowDigits k x (by change x<8^k;omega)) (O.lowDigits k i ti) eq
  unfold Pays at h
  have g := Nat.mul_le_mul_right (22^a) h
  rw [e,Nat.mul_right_comm] at g
  have q := Nat.le_of_mul_le_mul_right g (Nat.pow_pos (by decide))
  rw [Nat.mul_comm _ (22^a),Nat.mul_comm _ (25^a),Nat.mul_sub] at q
  omega

def clip (k : Nat) (x : Nat) := min x (8^k-1)

theorem chargeStep (ha : a=1 ∨ a=2) (v : Valid a k f)
    (ti : i<8^k) (tag : Tagged a a 0 i x) (step : y+O.s i≤x+O.s x+a) :
    22^a*f (clip k y)≤22^a*f (clip k x)+25^a*price k (O.s i) := by
  have hy : clip k y<8^k := by unfold clip;omega
  by_cases low : clip k y≤clip k x
  · have g := v.mono low (by unfold clip;omega)
    have := Nat.mul_le_mul_left (22^a) g
    omega
  have hx : x<clip k y := by unfold clip at *;omega
  rw [show clip k x=x by unfold clip;omega]
  let l := O.s x+a-O.s i
  have cl : clip k y≤y := Nat.min_le_left _ _
  have eq : O.s x+a=O.s i+l := by unfold l;omega
  exact exchange v hx hy ti eq (by omega) (jumpClass ha tag eq.symm)

theorem pathCost (ha : a=1 ∨ a=2) (v : Valid a k f)
    (time : j≤8^k) (tag : Tagged a a 0 i x)
    (p : Track a 0 i x j y) :
    22^a*f (clip k y)≤22^a*f (clip k x)+25^a*clock k j := by
  induction p with
  | start => omega
  | @step t u z past le _ ih =>
    have h := chargeStep ha v time (past.tagged tag) (y:=z) le
    have b := ih (by omega)
    rw [clock,Nat.mul_add];omega

theorem delay (ha : a=1 ∨ a=2) : DelayLaw a := by
  intro k hk i j x y time low tag path
  have sm : 8^(k-7)<8^k := O.powStrict (show k-7<k by omega)
  have t : 4097*8^(k-5)≤8^k := by
    have p := Nat.mul_le_mul_right (8^(k-5)) (by decide : 4097≤8^5)
    rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : 5≤k)] at p
    exact p
  obtain ⟨f,v,endBound⟩ := potential ha (by omega : 8≤k)
  have q := pathCost ha v (Nat.le_trans time t) tag path
  rw [show clip k x=x by unfold clip;omega] at q
  have start := Nat.le_trans (initialCost v (by omega : x<8^k))
    (Nat.mul_le_mul_left 2 (clockMono k low))
  have cap := Nat.add_le_add (Nat.mul_le_mul_left (22^a) start)
    (Nat.mul_le_mul_left (25^a) (clockMono k time))
  have strict := Nat.lt_of_le_of_lt (Nat.le_trans q cap) (compare ha hk)
  by_cases high : 8^k≤y
  · rw [show clip k y=8^k-1 by unfold clip;omega] at strict
    exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_left _ endBound) strict)
  omega

end Classification.Octal.Cost

namespace Classification.Octal

theorem fromEntries (one : EntryLaw second 1) (three : EntryLaw first 3) (e : Nat) :
    ExactCycles 8 7 e :=
  fromLaws (Cost.delay (.inl rfl)) (Cost.delay (.inr rfl)) one three e

end Classification.Octal
