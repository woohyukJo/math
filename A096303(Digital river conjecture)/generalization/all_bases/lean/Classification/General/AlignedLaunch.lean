import Classification.General.CellLaunch
import Classification.General.LevelCrossing

/-!
Every aligned nonnegative shift U with A = C+s(U) has the same
propagation rule. Digit subadditivity suffices between launches. At
the beginning of a cell the coefficient is either C or at least C+D.
-/
namespace Classification.General.Launch

open Matched

variable {b h I M p B k E U start stop : Nat} {A C : Int}
  {allow : Int → Prop} {X : Nat → Int}

theorem boost_of_offset (hb : 2 ≤ b) (high : (Reverse.margin b : Int) ≤ C+↑(b-1 : Nat))
    (offset : A = C+digits b U) (B : Nat) :
    Boost b C (coefficient b A (U+B) B) := by
  have le := digits_add_le b U B
  have mod : (digits b U + digits b B) % (b-1) = digits b (U+B) % (b-1) := by
    rw [Nat.add_mod, digits_mod hb, digits_mod hb, ← Nat.add_mod, digits_mod hb]
  unfold Boost coefficient
  refine ⟨by omega,?_⟩
  rcases Nat.eq_or_lt_of_le le with eq|lt
  · left; omega
  have dvd : b-1 ∣ digits b U + digits b B - digits b (U+B) := by
      have ho := Nat.mod_add_div (digits b U + digits b B) (b-1)
      have hr := Nat.mod_add_div (digits b (U+B)) (b-1)
      rw [mod] at ho
      have := Nat.dvd_sub (Nat.dvd_mul_right (b-1) ((digits b U+digits b B)/(b-1)))
        (Nat.dvd_mul_right (b-1) (digits b (U+B)/(b-1)))
      rwa [show digits b U+digits b B-digits b (U+B) =
        (b-1)*((digits b U+digits b B)/(b-1)) - (b-1)*(digits b (U+B)/(b-1)) by omega]
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dvd
  right; omega

theorem Free.lower (run : Free b h A allow X start stop)
    (offset : A=C+digits b U) (lo : start ≤ U+B) (last : U+E ≤ stop) :
    WaitLevel.Lower b (b^h) C (fun t => X (U+t)) B E := by
  intro t low high nonnegative
  change 0 ≤ X (U+t) at nonnegative
  have step := run.steps (U+t) (by omega) (by omega)
  simp only [Chart.raw,if_pos nonnegative,Chart.positive,Nat.add_assoc] at step
  have := digits_add_le b U t
  refine ⟨run.top _ (by omega) (by omega),?_⟩
  dsimp only
  omega

theorem Kit.one (kit : Kit b p I M C allow) (run : Free b h A allow X start stop)
    (offset : A=C+digits b U) (high : (Reverse.margin b : Int) ≤ C+↑(b-1 : Nat))
    (align : b^p ∣ U) (level : B=0 ∧ k=h ∨ WaitLevel.Exact b B k) (le : p ≤ k)
    (lo : start ≤ U+B) (hi : U+(B+b^p) ≤ stop)
    (init : WaitLevel.Close b B k (X (U+B)) ∨ (B : Int) ≤ X (U+B+1)) :
    WaitLevel.Land (b^p) (B+b^p) (fun t => X (U+t)) := by
  have hb := kit.base
  have spatial : b^p ∣ B := by
    rcases level with ⟨rfl,_⟩|order
    · exact Nat.dvd_zero _
    exact Nat.dvd_trans (Nat.pow_dvd_pow b le) order.dvd
  have cell : Cell b h p k (U+B) B := ⟨Nat.dvd_add align spatial,level,le⟩
  obtain ⟨j,bound,hit⟩ := kit.land cell run (boost_of_offset (by omega) high offset B)
    lo (by omega) init
  exact ⟨B+j,by omega,by omega,by simpa only [Nat.add_assoc] using hit⟩

/-- At an arbitrary later aligned clock there is a watched level at
least as large as the clock, with the deficit paid at its own order. -/
theorem Kit.propagate (kit : Kit b p I M C allow) (run : Free b h A allow X start stop)
    (offset : A=C+digits b U) (high : (Reverse.margin b : Int) ≤ C+↑(b-1 : Nat))
    (align : b^p ∣ U) (level : B=0 ∧ k=h ∨ WaitLevel.Exact b B k) (le : p ≤ k)
    (lo : start ≤ U+B) (hi : U+E ≤ stop)
    (reach : B+b^p ≤ E) (last : b^p ∣ E) (room : E < b^h)
    (init : WaitLevel.Close b B k (X (U+B)) ∨ (B : Int) ≤ X (U+B+1)) :
    0 ≤ X (U+E) ∧ ∃ Y r, E ≤ Y ∧ Y < b^h ∧ p ≤ r ∧
      WaitLevel.Exact b Y r ∧ WaitLevel.Close b Y r (X (U+E)) := by
  have hb := kit.base
  have pos : 0 < b^p := Nat.pow_pos (by omega)
  have first := kit.one run offset high align level le lo (by omega) init
  have div : b^p ∣ B := by
    rcases level with ⟨rfl,_⟩|order
    · exact Nat.dvd_zero _
    exact Nat.dvd_trans (Nat.pow_dvd_pow b le) order.dvd
  have lower := run.lower offset lo hi
  have ready := kit.wait
  have exactStart := ready.begin (Nat.le_refl p) (by omega) (by omega)
    (Nat.dvd_add div (Nat.dvd_refl _)) first
    (fun t a z => lower t (by omega) (by omega))
  have end' := WaitLevel.InWait.chain ready (Nat.le_refl _) exactStart
    (Nat.dvd_add div (Nat.dvd_refl _)) reach last room
    (fun t ht => lower t (by omega))
    (fun Y r ge fit large ex near =>
      kit.one run offset high align (.inr ex) large (by omega) (by omega) (.inl near))
  exact WaitLevel.InWait.finish (E:=E) (X:=fun t => X (U+t)) ready (Nat.le_refl _) end'

end Classification.General.Launch
