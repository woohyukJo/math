import Classification.General.RadixLeft

/-! The common early condition forces a hold past the lower cutoff whenever the following block is missed. Block two uses the separate one-unit delay. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

open Matched
variable {q F M' : Nat} {d p : Int} {σ : Chart.State}

variable {plan : Plan} {D₀ : Nat}

open Classification.General.Launch Physical
variable {I : Nat}

theorem Ready.force (a : Ready c plan A h M)
    (base : 11≤b) (edge : BridgeBoundary b e d0 h Y A) (hx : Permitted e x)
    (start : entryCutoff b d0 x A<h) (phase : (2^k*c.seed+(x+e))%(b-1)=0)
    (space : j+1+2≤b) (cut : beta (j+1)*b^(h-1)≤U) (top : U<b^h)
    (wide : ∀ i<c.groups, W≤plan.left j i)
    (terminal : EndBound b h U W (A+↑(j+1)) (AllPhases c.asRow))
    (miss : Outside c plan A M e h Y x k j) :
    ∃ s, BlockMark b e h Y x A (j+1) s ∧ Beyond b e h Y x A (j+1) s := by
  obtain ⟨t,u,E⟩ := edge.first_entry (by omega) hx start space
  obtain ⟨t',u',next,left,_⟩ := miss
  have tr := edge.block_trace c.base (by omega) E next a.reverse a.room
  apply Classical.byContradiction;intro absent
  have quiet : MarksThrough b e h Y x (j+1) t u U A := by
    intro s mark
    apply Nat.le_of_not_gt;intro early
    refine absent ⟨s,mark,?_⟩
    intro t₁ u₁ first
    obtain ⟨rfl,rfl⟩ := E.unique first
    exact Nat.lt_of_le_of_lt cut early
  apply left
  rcases E.free_tail (r:=c.asRow) edge base (by omega : j+2≤b) phase tr top quiet with
    tiny|⟨X,run,close,last,eq⟩
  · exact plan.small c.base tiny _ _
  have end' := terminal X run close last u' eq
  have le := Nat.mul_le_mul_right (b^(h-1))
    (Nat.mul_le_mul_left 2 (wide (incoming c k t') (Nat.mod_lt _ c.positive)))
  exact Nat.le_trans end' (Nat.add_le_add_right le _)

theorem Widths.force (widths : Widths c plan A N) (a : Ready c plan A h M)
    (kit : DelayPlan b L I W A (AllPhases c.asRow)) (hh : delayCutoff b L≤h)
    (edge : BridgeBoundary b e d0 h Y A) (hx : Permitted e x)
    (start : entryCutoff b d0 x A<h) (phase : (2^k*c.seed+(x+e))%(b-1)=0)
    (lo : 2≤j) (hi : j≤N+2) (miss : Outside c plan A M e h Y x k (j-1)) :
    ∃ s, BlockMark b e h Y x A j s ∧ Beyond b e h Y x A j s := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : j≠0)
  have base := widths.base
  have := widths.space
  have wide := widths.feed j (by omega) (by omega)
  have enough := cutoff_order hh
  have pos : 1≤h := by omega
  by_cases two : j=1
  · subst j
    have low : beta (1+1)*b^(h-1)≤b^(h-1)+b^(h-2) := by simp [beta]
    have := width_lt (by omega : 2≤b) pos (by omega : 2<b)
    have := Nat.pow_le_pow_right (by omega : 0<b) (by omega : h-2≤h-1)
    exact a.force (j:=1) (W:=1) base edge hx start phase (by omega) low
      (by omega) wide (kit.two_end hh) miss
  have small : j+1<b := by omega
  have count : beta (j+1)=j+1 := if_neg (by omega)
  rw [count] at wide
  have terminal := ordinary_end (kit.kits (h-1) (by omega)) pos
    (Nat.succ_pos j) small kit.high
  exact a.force base edge hx start phase (by omega) (by rw [count];exact Nat.le_refl _) (width_lt (by omega) pos small)
    wide terminal miss

end Classification.General.Radix
