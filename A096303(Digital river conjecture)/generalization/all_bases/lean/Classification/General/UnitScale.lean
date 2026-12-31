import Classification.General.UnitPrefixes
import Classification.General.LossCriterion

/-! The deadline and a local window imply a full transfer, including
late entries after the first or second clock cut. -/
namespace Classification.General.UnitTurn

open UnitPrice Matched

variable {b n j V g : Nat} {d : Int} {allow : Int → Prop} {r : Obstruction.Row}

theorem Scale.front (s : Scale r.b d (Group r g) n j V) (bound : Deadlines r d g) :
    First r.b d (Group r g) n (cap r.b n) (cap r.b (n+1)) := by
  intro p lo hi x order stop init seg ok phase
  have hb := s.base
  let A := r.b^(n-1)+r.b^(n-2)
  let Y := r.b^n
  have early (t : Nat) (l : lo ≤ t) (u : t ≤ hi) (short : t ≤ A) : x t < Y :=
    bound s.deep l short init (seg.portion.restrict (Nat.le_refl _) u) ok
      (phase.restrict (Nat.le_refl _) u)
  by_cases short : hi ≤ A
  · have h := early hi order (Nat.le_refl _) short
    unfold Y at *
    exact ⟨by omega,fun _ => by omega⟩
  let start := max lo A
  have live : lo ≤ start := Nat.le_max_left _ _
  have len : start ≤ hi := by unfold start; omega
  have entry : x start ≤ Y+cap r.b n := by
    by_cases cut : lo ≤ A
    · rw [show start=A from Nat.max_eq_right cut]
      have := early A cut (by omega) (Nat.le_refl _)
      omega
    rw [show start=lo from Nat.max_eq_left (by omega)]
    have := cap_fits hb s.deep
    unfold Y
    omega
  have run := s.across (Nat.dvd_refl _) (s.first_paid (Nat.le_max_right lo A) stop)
    (seg.portion.restrict live (Nat.le_refl _)) ok (phase.restrict live (Nat.le_refl _))
    len entry (fun t l u => first_fresh (by omega) s.cost seg.portion (by omega) u)
  refine ⟨by have := run.1; omega,?_⟩
  intro endtime
  subst hi
  exact s.first_end run

theorem Scale.back (s : Scale b d allow n j V) : Final b d allow n := by
  intro p lo hi x order stop two short seg ok phase
  have hb := s.base
  have cost := s.cost
  have late := s.clock
  let Y := 2*b^n
  let t := max lo Y
  have start : lo ≤ t := Nat.le_max_left _ _
  have low : Y ≤ t := Nat.le_max_right _ _
  have live : t ≤ hi := by unfold t Y; omega
  have init : 2*x t ≤ 3*b^n := short
  have small (i : Nat) (l : t ≤ i) (u : i ≤ hi) (near : i ≤ t+b^j) : x i < Y := by
    have h := CutGap.jump seg (by omega) (by omega) start l u
    have room := Nat.mul_le_mul_right (b*(n+1)) (by omega : i-t ≤ b^j)
    rw [Nat.mul_comm (b^j)] at room
    unfold Y
    omega
  have full : 6*b^n ≤ b^(n+1) := by
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  by_cases near : hi ≤ t+b^j
  · have h := small hi live (Nat.le_refl _) near
    unfold Y at *
    omega
  let i := max lo (Y+b^j)
  have begin : lo ≤ i := Nat.le_max_left _ _
  have li : Y+b^j ≤ i := Nat.le_max_right _ _
  have room : t ≤ i ∧ i ≤ t+b^j := by unfold t i; omega
  have e := small i room.1 (by omega) room.2
  have run := s.across (Nat.dvd_mul_left _ _) (s.second_paid li stop)
    (seg.portion.restrict begin (Nat.le_refl _)) ok (phase.restrict begin (Nat.le_refl _))
    (by omega) (by unfold Y at *; omega)
    (fun z l u => second_fresh (by omega) cost seg.portion (by omega) u
      (by have := Nat.pow_pos (n:=n) (by omega : 0 < b); unfold Y at *; omega))
  have := run.1
  omega

theorem Scale.transfer (s : Scale r.b d (Group r g) n j V) (bound : Deadlines r d g) :
    Transfer r.b d (Group r g) n (cap r.b n) (cap r.b (n+1)) := by
  have hb := s.base
  have h := cap_fits hb s.deep
  exact ⟨by omega,s.cost,allowance _ _,Nat.lt_of_le_of_lt (cap_mono _ _) h,h,
    s.front bound,s.back⟩

theorem transfer_from17 (hr : r ∈ Obstruction.rows) (hb : 43 ≤ r.b)
    (cost : d ≤ 1) (early : Deadlines r d g)
    (seed : SmallPeak r.b (d-1) (Group r g)) (hn : 17 ≤ n) :
    Transfer r.b d (Group r g) n (cap r.b n) (cap r.b (n+1)) := by
  obtain ⟨_,_,s⟩ := long_scale hb cost (fun _ h => rotates_group hr h g) seed hn
  exact s.transfer early

end Classification.General.UnitTurn
