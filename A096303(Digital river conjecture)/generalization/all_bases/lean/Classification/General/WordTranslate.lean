import Classification.General.WordPath
import Classification.General.LateTail

/-!
Translate a chain on the middle cell by d = m*b³. Both the clock
deficit and the position deficit decrease by d. This shifts the two
digit sums by exactly m. The nonnegative-height test at the original
cell guarantees that no extra high digit enters the translated bound.
-/
namespace Classification.General.LowerWord
open ExitEval Matched

variable {J : Job} {b d m t v z goal start w : Nat}

theorem trim_mod {D : Nat} (small : d ≤ w) (fit : d ≤ v)
    (same : w%D = v%D) : (w-d)%D = (v-d)%D := by
  apply Int.ofNat_inj.mp
  rw [Int.ofNat_emod,Int.ofNat_emod,Int.emod_eq_emod_iff_emod_sub_eq_zero,
    Int.ofNat_sub small,Int.ofNat_sub fit,show (w:Int)-d-(v-d) = w-v by omega]
  exact Int.emod_eq_zero_of_dvd (residue same)

theorem Step.enough (step : Step J t v z) (mem : J ∈ roster) (early : t < 2*J.b^3)
    (fit : d+3*J.b^3 ≤ J.b^4) : J.clearance + d ≤ v+1 := by
  have := (setup mem).2.2.2.2.2.2.2.2.1
  have := step.lead
  omega

theorem Step.shift (step : Step J t v z) (mem : J ∈ roster)
    (shift : d = m*J.b^3) (time : J.b^3 ≤ t) (early : t < 2*J.b^3)
    (small : v < J.b^4) (fit : d+3*J.b^3 ≤ J.b^4) (out : d ≤ z) :
    Step J (t+d) (v-d) (z-d) := by
  have hb := base mem
  have hb2 : 2 ≤ J.b := by omega
  have delay := (setup mem).2.2.2.2.2.2.2.2.2
  have cap := step.enough mem early fit
  have := (clearance mem).1
  have old := step.lead
  have plenty := step.small
  have inc (u : Nat) (le : d+u < J.b^4) :
      digits J.b (d+u) = m + digits J.b u := by
    rw [shift] at le ⊢
    exact digits_top (h:=4) hb2 (by decide) le
  have clock : digits J.b (J.b^4-1-t) =
      m + digits J.b (J.b^4-1-(t+d)) := by
    have h := inc (J.b^4-1-(t+d)) (by omega)
    rwa [show d+(J.b^4-1-(t+d))=J.b^4-1-t by omega] at h
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_,?_⟩
  · intro u h eq
    have mod : (d+u)%(J.b-1) = v%(J.b-1) := by
      rw [← Nat.add_mod_mod,eq,Nat.add_mod_mod,Nat.add_sub_of_le (by omega : d ≤ v)]
    have src := step.price (d+u) (by omega) mod
    rw [inc u (by omega),clock] at src
    omega
  have div := digit_dvd hb2 d
  have plus := inc 0 (by omega)
  rw [Nat.add_zero,digits_zero,Nat.add_zero] at plus
  rw [plus] at div
  rw [show ((↑(z-d : Nat) : Int)+J.a+digits J.b (J.b^4-1-(t+d))-2*↑(v-d : Nat)) =
      ((z:Int)+J.a+digits J.b (J.b^4-1-t)-2*v) - ((m:Int)-d) by omega]
  exact Int.dvd_sub step.progression div

theorem Chain.shift (p : Chain J (J.b^4) (J.b^3) (2*J.b^3) start goal)
    (mem : J ∈ roster) (shift : d = m*J.b^3) (fit : d+3*J.b^3 ≤ J.b^4)
    (beginAt : d ≤ start) (endAt : d ≤ goal) :
    Chain J (J.b^5) (J.b^3+d) (2*J.b^3+d) (start-d) (goal-d) := by
  obtain ⟨ord,x,entry,same,last,step⟩ := p
  let f (i : Nat) := x (i-d)-d
  have value (i : Nat) : f (i+d) = x i-d := by unfold f; rw [Nat.add_sub_cancel]
  have full (i : Nat) (l : J.b^3 ≤ i) (u : i ≤ 2*J.b^3) : d ≤ x i := by
    by_cases eq : i = 2*J.b^3
    · rwa [eq,last]
    have := (step i l (by omega)).2.enough mem (by omega) fit
    have := (clearance mem).1
    omega
  refine ⟨by omega,f,?_,?_,?_,?_⟩
  · rw [value]; omega
  · rw [value]
    exact trim_mod (by omega) beginAt same
  · rw [value,last]
  intro i l u
  obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ i)
  rw [Nat.add_comm] at eq
  subst i
  rw [show t+d+1=t+1+d by omega,value,value]
  obtain ⟨small,rule⟩ := step t (by omega) (by omega)
  exact ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ _) rule.small,
    rule.shift mem shift (by omega) (by omega) small fit (full _ (by omega) (by omega))⟩

end Classification.General.LowerWord
