import Classification.General.PreInnerStrict
import Classification.General.PreInnerBoost

/-!
The last matched block begins at I=(b−1)R and position bI. A nonnegative
excess in its first four clocks suffices. If bI was attained during the
previous block, a carry repair supplies such an excess without having to
assume that the earlier attainment was permanent.
-/
namespace Classification.General.PreInner

open Barrier Reverse Projection

variable {b n i h a t u j s T Y : Nat} {x : Nat → Int} {A p : Int}

def over (T Y : Nat) (x : Nat → Int) (t : Nat) : Int := x (T+t)-↑Y

theorem Run.matched (R : Run b n i (b^(n-1)) A x) (hb : 2 ≤ b)
    (time : T = a*b^h) (space : Y = a*b^(h+1))
    (start : i ≤ T+t) (limit : T+t < b^(n-1)) (localTime : t < b^h)
    (low : 0 ≤ over T Y x t) (high : over T Y x t < ↑(b^(h+1) : Nat)) :
    over T Y x (t+1) = Chart.positive b A t (over T Y x t).toNat := by
  have moved : (x (T+t)).toNat = Y+(over T Y x t).toNat := by unfold over at *; omega
  have d : digits b (x (T+t)).toNat = digits b a + digits b (over T Y x t).toNat := by
    rw [moved,show Y+(over T Y x t).toNat = a*b^(h+1)+(over T Y x t).toNat by rw [space],
      digits_prefix hb _ _ _ (by omega)]
  have clock : digits b (T+t) = digits b a + digits b t := by rw [time,digits_prefix hb _ _ _ localTime]
  have st := R.step (T+t) start limit
  have pos : 0 ≤ x (T+t) := by unfold over at low; omega
  rw [Chart.raw, if_pos pos, Chart.positive] at st
  dsimp only at st
  rw [clock,d] at st
  have hx : x (T+t) = over T Y x t + ↑Y := by unfold over; omega
  rw [show over T Y x (t+1) = x (T+t+1)-↑Y by unfold over; rw [Nat.add_assoc],
    Chart.positive]
  omega

theorem Run.final (R : Run b (h+2) i (b^(h+1)) A x) (band : Band b A)
    (hh : 2 ≤ h) (stable : StableNonzero b p)
    (phase : ∀ t, i ≤ t → t < b^(h+1) → Chart.Normal b A ⟨t,x t⟩ p)
    (before : i ≤ pivot b h) (loc : pivot b h ≤ t) (early : t ≤ pivot b h+3)
    (hit : ↑(pivot b (h+1)) ≤ x t) : False := by
  have hb := band.base
  have hb' : 2 ≤ b := by omega
  let I := pivot b h
  let Y := pivot b (h+1)
  let y := over I Y x
  have left : I ≤ t := loc
  have wide : I+b^h = b^(h+1) := width hb' _
  have height : Y+b^(h+1) = b^(h+2) := width hb' _
  have start : 0 ≤ y (t-I) := by
    unfold y over
    rw [Nat.add_sub_of_le left]
    change ↑Y ≤ x t at hit
    omega
  have entry : i ≤ I := before
  have prior (j : Nat) (hj : j < b^h) : y j < ↑(b^(h+1) : Nat) := by
    have := R.below (I+j) (by omega) (by omega)
    unfold y over
    omega
  have cost : Matched.coefficient b A I Y = A := by
    unfold Matched.coefficient I Y pivot
    rw [digits_shift hb', digits_shift hb']
    omega
  apply strict band (by omega : 3 ≤ h+1) (x := y) (i := t-I) (p := (2 : Int)^I*p)
  refine ⟨by change t ≤ I+3 at early; omega,start,stable.advance I,?_,?_,?_⟩
  · intro j _ hj
    exact prior j hj
  · intro j _ hj pos
    change j+1 < b^h at hj
    exact R.matched hb' (show I = (b-1)*b^h from rfl) (show Y = (b-1)*b^(h+1) from rfl)
      (by omega) (by change I+j < b^(h+1); omega) (by omega) pos (prior j (by omega))
  · intro j _ hj pos
    change j < b^h at hj
    have pre := phase (I+j) (by omega) (by omega)
    have small : (Y : Int) ≤ x (I+j) := by unfold y over at pos; omega
    let z := fun r => (x r).toNat
    have val : (z (I+j) : Int) = x (I+j) := Int.toNat_of_nonneg (by omega)
    have good : Chart.Normal b A ⟨I+j,↑(z (I+j))⟩ p := by rw [val]; exact pre
    have out := Matched.normal_drop (x := z) (T := I) (Y := Y) hb' (by omega) (by omega) good
    rw [cost,Nat.add_sub_cancel_left] at out
    have e : (↑(Matched.drop I Y z j) : Int) = y j := by
      unfold Matched.drop y over
      omega
    rwa [e] at out

theorem Run.lower (R : Run b n i (b^(n-1)) A x) (hA : ↑(margin b) ≤ A)
    (hl : i ≤ t) (hu : t < b^(n-1)) (pos : 0 ≤ x t) :
    x t + digits b (x t).toNat + margin b - digits b t ≤ x (t+1) := by
  have st := R.step t hl hu
  rw [Chart.raw, if_pos pos, Chart.positive] at st
  dsimp only at st
  omega

theorem Run.restore (R : Run b (h+2) i (b^(h+1)) A x) (band : Band b A)
    (hh : 5 ≤ h) (before : i ≤ t)
    (time : t ≤ pivot b h) (room : pivot b h-t ≤ b^h)
    (hit : ↑(pivot b (h+1)) ≤ x t) :
    ∃ s, pivot b h ≤ s ∧ s ≤ pivot b h+3 ∧ ↑(pivot b (h+1)) ≤ x s := by
  have hb := band.base
  have hb' : 2 ≤ b := by omega
  have pay := band.margin
  have carry : Carry b (h+1) (pivot b h) := by
    refine ⟨by omega,by omega,b-1,by omega,?_,?_⟩
    · intro hd
      have := Nat.le_of_dvd (by omega : 0 < b-1) hd
      omega
    · rw [Nat.add_sub_cancel]
      rfl
  have scale : b*pivot b h = pivot b (h+1) := by
    rw [pivot,pivot,Nat.mul_left_comm,← Nat.pow_succ']
  have wide := width hb' h
  have height : pivot b (h+1)+b^(h+1) = b^(h+2) := width hb' _
  have pos := pow_grows hb' h
  have high := pow_grows hb' (h+1)
  generalize rem : pivot b h-t = l
  induction l using Nat.strongRecOn generalizing t with
  | ind l ih =>
    by_cases done : pivot b h = t
    · exact ⟨t,by omega,by omega,hit⟩
    have steps : Lower b (margin b) (b^(h+2)) (b^(h+1)-1) x t :=
      fun j hj hu p _ => R.lower (by omega) (by omega) (by change j < b^(h+1); omega) p
    have current := R.lower (by omega) before (by change t < b^(h+1); omega) (by omega)
    have dig := digits_power_bound hb' (by omega : t < b^(h+1))
    have loss : ↑(b*pivot b h : Nat)-1-x (t+1) < ↑((b-1)*(h+1)) := by omega
    have rep := carry.repair (Nat.le_refl _) steps (by omega) (by omega)
      (by rw [Nat.add_sub_cancel]; exact room) (by omega) loss
    obtain ⟨s,hs,hs',good,_⟩ := rep.recover
    unfold deficit at good
    by_cases reach : pivot b h ≤ s
    · exact ⟨s,reach,hs',by omega⟩
    exact ih (pivot b h-s) (by omega) (by omega) (by omega) (by omega) (by omega) rfl

end Classification.General.PreInner
