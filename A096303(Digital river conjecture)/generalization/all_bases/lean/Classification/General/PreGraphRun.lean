import Classification.General.PreGraphCap

/-! Iteration of the partial-cell cap and construction of the high observation graph on any admissible ordinary path. -/
namespace Classification.General.PreFast.FastGraph
open Matched Chain
open PreTerminal (Mark Seen Event)
variable {b h g k r F l i j q d n t K L U N W M lo hi u v s H T Y : Nat}
  {allow : Int → Prop} {p A π : Int} {x y : Nat → Nat} {c a e : Mark}

theorem layers {r : Obstruction.Row} {D : Requests.Data} {P : Mark → Prop}
    (hr : r ∈ Obstruction.rows) (hb : 128≤r.b)
    (span : 5*((g:Int)-D.floorMin)≤3*(r.b:Int)) (cap : g+1≤r.b)
    (data : Physical.Pre.FastRecords r D i g L U N P)
    (first : Physical.Pre.First r i g) :
    ∃ H, ∀ h≥H, Layer r.b h g L (Group r i) := by
  obtain ⟨M,test⟩ := caps hb (.inl span) cap (fun _ hk => rotates_group hr hk i)
    (data.stage N (Nat.le_refl _)).peak first.2
  obtain ⟨R,hold⟩ := PreUnitLift.retention (by omega : 2≤r.b) 0 (by decide : 0<4)
  refine ⟨N+M+R+8,?_⟩
  intro h high
  have z := data.stage h (by omega)
  refine ⟨hb,by omega,rotates_group hr (by omega) i,hold _ (by omega),?_,?_,
    D.floorMin,test (h-1) (by omega)⟩
  · have := z.smallEntry;omega
  have jump := z.jump
  rw [Int.toNat_ofNat] at jump
  have := PreTerminal.fresh r.b L h;omega

namespace Layer
variable (w : Layer b h g L allow)
include w

theorem ceiling (fee : r≤1) (path : ExactPortion b (g+r:Nat) lo hi x)
    (ok : allow p) (phase : PortionPhase b (g+r:Nat) lo hi x p)
    (start : x lo≤width b*b^h)
    (under : ∀ t, lo≤t → t<hi → x t<b^(h+2))
    (pos : 1≤j) (top : j≤b) (l : lo≤t) (u : t≤hi) (stop : t≤j*b^h) :
    x t≤j*b^(h+1)+PreTerminal.entry b L h := by
  induction j generalizing t with
  | zero => omega
  | succ j ih =>
    by_cases eq : j=0
    · subst j
      have bound := w.one fee (q:=0) (by omega) (path.restrict (Nat.le_refl _) u) ok
        (phase.restrict (Nat.le_refl _) u) (by simp) l stop
        (by simpa using start) (fun i il it => under i il (by omega))
      exact bound
    by_cases early : t≤j*b^h
    · have bound := ih (by omega) (by omega) l u early
      rw [Nat.succ_mul];omega
    let s := max lo (j*b^h)
    have ls : lo≤s := Nat.le_max_left _ _
    have time : j*b^h≤s := Nat.le_max_right _ _
    have endAt : s≤t := by unfold s;omega
    have init : x s≤j*b^(h+1)+width b*b^h := by
      by_cases live : lo≤j*b^h
      · rw [show s=j*b^h by unfold s;omega]
        have high := ih (by omega) (by omega) live (by omega) (Nat.le_refl _)
        have := w.size;omega
      rw [show s=lo by unfold s;omega];omega
    exact w.one fee top (path.restrict ls u) ok (phase.restrict ls u) time endAt stop init
      (fun i il it => under i (by omega) (by omega))

theorem make (path : ExactPortion b (g+1:Nat) lo hi x)
    (ok : allow p) (phase : PortionPhase b (g+1:Nat) lo hi x p)
    (ord : lo≤hi) (stop : hi≤b^(h+1)) (start : 20*x lo≤b^(h+1))
    (under : ∀ t, lo≤t → t<hi → x t<b^(h+2)) : Run b h g L allow lo hi x := by
  refine ⟨w.base,ord,stop,start,w.small,w.fee,w.keep,w.rot,path,⟨p,ok,phase⟩,?_⟩
  intro j pos high t
  exact w.ceiling (Nat.le_refl 1) path ok phase (by have := w.size;omega) under pos high
end Layer

end Classification.General.PreFast.FastGraph
