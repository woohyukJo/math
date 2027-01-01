import Classification.General.PreGraphCore

/-! Projection of a high observation at any cut after the first. The entry bound is needed only at the preceding cut and at a fresh crossing. -/
namespace Classification.General.PreFast.FastGraph
open Matched Chain
open PreTerminal (Mark Seen Event)
variable {b h g k l i j q d n t K L U N W M lo hi u v s H w T Y : Nat}
  {allow : Int → Prop} {p A π : Int} {x y : Nat → Nat} {c a e : Mark}

structure Run (b h g L : Nat) (allow : Int → Prop) (lo hi : Nat) (x : Nat → Nat) : Prop where
  base : 128≤b
  order : lo≤hi
  stop : hi≤b^(h+1)
  init : 20*x lo≤b^(h+1)
  small : 20*PreTerminal.entry b L h≤b^(h+1)
  fee : (b-1)*(h+2)+(g+1)≤PreTerminal.entry b L h
  keep : PreUnitLift.Retain b 0 4 (h+1)
  rot : Rotates (b^h) allow
  path : ExactPortion b (g+1:Nat) lo hi x
  tag : ∃ p, allow p ∧ PortionPhase b (g+1:Nat) lo hi x p
  cap : ∀ j, 1≤j → j≤b → ∀ t, lo≤t → t≤hi → t≤j*b^h →
    x t≤j*b^(h+1)+PreTerminal.entry b L h

namespace Run
variable (run : Run b h g L allow lo hi x)
include run

theorem prefix_bound (a : Event ((q+1)*b^h) ((q+1)*b^(h+1)) lo t x c)
    (low : 8*c.miss≤b^(h+1)) (tall : t≤hi) (pos : 1≤q) (top : q<b) :
    q*b^h<t ∧ q*b^(h+1)≤x t ∧ c.gain≤PreTerminal.entry b L h := by
  have := a.value
  have := run.small
  have := a.clock
  have := run.cap (q+1) (by omega) top t a.ord tall (by omega)
  have z := a.kind
  have p := Nat.pow_pos (by have := run.base;omega : 0<b) (n:=h+1)
  have e := a.value
  rw [Nat.succ_mul] at e
  refine ⟨Nat.lt_of_not_ge ?_,by omega,by omega⟩
  intro short
  have := run.cap q pos (by omega) t a.ord tall short
  omega

theorem project (a : Event ((q+1)*b^h) ((q+1)*b^(h+1)) lo t x c)
    (low : 8*c.miss≤b^(h+1)) (tall : t≤hi) (pos : 1≤q) (top : q<b) :
    vertex b h g L allow c := by
  obtain ⟨time,hit,gain⟩ := run.prefix_bound a low tall pos top
  obtain ⟨p,ok,phase⟩ := run.tag
  have hb : 2≤b := by have := run.base;omega
  have clock := a.clock
  have value := a.value
  rw [Nat.succ_mul] at clock value
  let s := max lo (q*b^h)
  have order := a.ord
  have u : s≤t := by unfold s;omega
  have ls : lo≤s := Nat.le_max_left _ _
  have start : q*b^h≤s := Nat.le_max_right _ _
  have init : x s≤q*b^(h+1)+PreTerminal.entry b L h := by
    by_cases before : lo≤q*b^h
    · rw [show s=q*b^h by unfold s;omega]
      exact run.cap q pos (by omega) _ before (by omega) (Nat.le_refl _)
    rw [show s=lo by unfold s;omega]
    have := run.init
    have := Nat.le_mul_of_pos_left (b^(h+1)) pos
    omega
  have cap : q*b^(h+1)≤b^(h+2) := by
    rw [Nat.pow_succ' (n:=h+1)]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨i,l,r,snap,above⟩ := UnitTurn.last_entry u init
    (fun j jl ju small => by
      have a' := run.path.growth hb (by omega : lo≤j) (by omega)
        (Nat.lt_of_lt_of_le small cap)
      rw [Int.toNat_ofNat] at a'
      have := run.fee;omega) hit
  have left := Nat.le_trans start l
  have moved := PreTerminal.shift hb (run.path.restrict (Nat.le_trans ls l) tall)
    left (Nat.le_trans tall run.stop) above (fun j u v => by
      rw [Nat.pow_succ' (n:=h+1)]
      exact Nat.lt_of_lt_of_le (a.below _ (by omega) v) (Nat.mul_le_mul_right _ top))
  have norm := PreTerminal.tag hb (phase.restrict (Nat.le_trans ls l) tall) left r above
  have rotated := run.rot _ (Nat.dvd_mul_left _ q) p ok
  refine ⟨by omega,gain,low,_,_,_,_,?_,moved,rotated,norm,?_,?_,?_,a.kind,?_⟩
  · rw [drop_eval x _ left];omega
  · omega
  · omega
  · rw [drop_eval x _ (Nat.le_of_lt time)];omega
  intro j l' u'
  have := a.below (q*b^h+j) (by omega) (by omega)
  rw [Nat.succ_mul] at this
  have := Nat.pow_pos (n:=h+1) (by omega : 0<b)
  unfold drop
  omega

theorem marked (cut : i*b^h≤hi) (pos : 2≤i) (top : i≤b) (high : High b h i lo x c) :
    vertex b h g L allow c := by
  obtain ⟨low,t,ev⟩ := high
  have := ev.clock
  apply run.project (q:=i-1) _ low (by omega : t≤hi) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1≤i)]
end Run

end Classification.General.PreFast.FastGraph
