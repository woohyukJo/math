import Classification.General.PreGraphWideStart

/-! For a wide start the rounded excess at the first cut is absorbed at the second cut. All subsequent caps are the same as for small starts. -/
namespace Classification.General.PreFast.FastGraph
open Matched Chain
open PreTerminal (Mark Seen Event)
variable {b h g k r F l i j q d n t K L U N W M lo hi u v s H T Y : Nat}
  {allow : Int → Prop} {p A π : Int} {x y : Nat → Nat} {c a e : Mark}

structure Wide (b h g L : Nat) (allow : Int → Prop) : Prop where
  layer : Layer b h g L allow
  first : ∀ {lo hi : Nat} {x : Nat → Nat} {p : Int},
    ExactPortion b g lo hi x → allow p → PortionPhase b g lo hi x p →
    lo≤hi → hi≤b^h → 8*x lo≤7*b^(h+1) →
      x hi≤b^(h+1)+width b*b^h

theorem wide (base : Sync.Grid.Base b g allow)
    (src : ∃ H, ∀ h≥H, Layer b h g L allow) :
    ∃ H, ∀ h≥H, Wide b h g L allow := by
  obtain ⟨H,test⟩ := src
  obtain ⟨J,grid⟩ := base.all
  obtain ⟨C,grow⟩ := affine_pow (by have := base.hb;omega : 2≤b) b (b*3)
  refine ⟨H+J+C+1,?_⟩
  rintro (_|h) hh
  · omega
  have big := grow h (by omega)
  have next := Nat.pow_le_pow_right (by have := base.hb;omega : 0<b) (show h≤h+1 by omega)
  refine ⟨test _ (by omega),?_⟩
  intro lo hi x p path ok phase l stop small
  exact wide_start base.hb base.top (grid h (by omega))
    (by rw [Nat.mul_add];omega) base.cap path ok phase l stop small

namespace Wide
variable (w : Wide b h g L allow)
include w

theorem cap (path : ExactPortion b g lo hi x) (ok : allow p)
    (phase : PortionPhase b g lo hi x p) (init : 8*x lo≤7*b^(h+1))
    (under : ∀ t, lo≤t → t<hi → x t<b^(h+2))
    (pos : 1≤j) (top : j≤b) (l : lo≤t) (u : t≤hi) (stop : t≤j*b^h) :
    x t≤j*b^(h+1)+width b*b^h ∧
    (2≤j → x t≤j*b^(h+1)+PreTerminal.entry b L h) := by
  induction j generalizing t with
  | zero => omega
  | succ j ih =>
    by_cases first : j=0
    · subst j
      rw [Nat.one_mul] at stop ⊢
      exact ⟨w.first (path.restrict (Nat.le_refl _) u) ok
        (phase.restrict (Nat.le_refl _) u) l stop init,by omega⟩
    have room := w.layer.size
    by_cases early : t≤j*b^h
    · have := (ih (by omega) (by omega) l u early).1
      rw [Nat.succ_mul];omega
    let s := max lo (j*b^h)
    have ls : lo≤s := Nat.le_max_left _ _
    have time : j*b^h≤s := Nat.le_max_right _ _
    have endAt : s≤t := by unfold s;omega
    have initial : x s≤j*b^(h+1)+width b*b^h := by
      by_cases live : lo≤j*b^h
      · rw [show s=j*b^h by unfold s;omega]
        exact (ih (by omega) (by omega) live (by omega) (Nat.le_refl _)).1
      rw [show s=lo by unfold s;omega]
      have := Nat.le_mul_of_pos_left (b^(h+1)) (by omega : 0<j);omega
    have result := w.layer.one (by decide : 0≤1) top (path.restrict ls u) ok
      (phase.restrict ls u) time endAt stop initial
      (fun i a b => under i (by omega) (by omega))
    exact ⟨Nat.le_trans result (Nat.add_le_add_left room.1 _),fun _ => result⟩
end Wide

end Classification.General.PreFast.FastGraph
