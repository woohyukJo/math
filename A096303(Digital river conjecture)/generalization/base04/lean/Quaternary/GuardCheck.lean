import Quaternary.Return
import Quaternary.Maximum
namespace Quaternary
open Base

def upper (x : Nat) := if x < 64 then lowMax x else high x

theorem upperSpec {x y : Nat} (hx : x ≤ y) (hy : y < 65536) : F x ≤ upper y := by
  unfold upper
  split
  · exact lowMaxSpec hx (by omega)
  exact highSpec hx hy

def hint (mask j : Nat) := (mask >>> (12*j))%4096

def goodStep (a b mask j : Nat) :=
  decide (hint mask j ≤ 9*a) &&
    decide (2 + hint mask j + ds j ≥ 3*b) &&
    (decide (j+1 ≥ 3*b) || decide (upper (hint mask (j+1)-1) ≤ hint mask j+ds j))

theorem fromHint (a b mask u w : Nat)
    (ok : allN (goodStep a b mask) (3*b) = true)
    (hb : 9*a ≤ 65535) (hwidth : ∀ j<3*b, hint mask j ≤ 4^a)
    (tiny : 4 ≤ a ∨ (a=b ∧ allN (fun x => decide (x+ds x+1 ≠ 3*a)) (hint mask 0)=true ∧ w=0 ∧ (u=0 ∨ upper (u-1)+4≤3*a)))
    (h1 : upper (hint mask 0-1)+1 ≤ 3*a+u)
    (h2 : 0 < u → 2 ≤ a ∧ u < 4^a ∧ upper (u-1)+2 ≤ 3*a+w)
    (h3 : 0 < w → w < 4^a ∧ upper (w-1)+6 ≤ 3*a)
    (hu : u < 65536) (hw : w < 65536)
    (k : Nat) (lo : a ≤ k) (hi : k ≤ b) : ∃ f, Guard k f := by
  have pow : 4^a ≤ 4^k := Nat.pow_le_pow_right (by decide) lo
  have g (j : Nat) (hj : j < 3*b) := allN_spec ok j hj
  simp only [goodStep,Bool.and_eq_true,Bool.or_eq_true,ds_eq,decide_eq_true_eq] at g
  refine ⟨hint mask,fun j hj => Nat.le_trans (hwidth j (by omega)) pow,?_,?_,?_⟩
  · intro j hj
    have := g j (by omega)
    omega
  · intro j hj x hx
    have := g (j+1) (by omega)
    have t := g j (by omega)
    have r := upperSpec (y := hint mask (j+1)-1) (x := x) (by omega) (by omega)
    omega
  · intro x hx e
    have b0 := (Nat.mod_lt (mask >>> (12*0)) (by decide : 0 < 4096))
    change hint mask 0 < 4096 at b0
    have t := upperSpec (x := x) (y := hint mask 0-1) (by omega) (by omega)
    have short : 4 ≤ k ∨ (3*k ≤ F x ∧ F (F x-3*k)+4 ≤ 3*k) := by
      rcases tiny with a|⟨h,chk,_,m⟩
      · omega
      have z := of_decide_eq_true (allN_spec chk _ hx)
      rw [ds_eq] at z
      change F x+1 ≠ 3*a at z
      have p := upperSpec (x := F x-3*k) (y := u-1) (by omega) (by omega)
      omega
    dsimp only
    refine ⟨?_,short,?_⟩
    · by_cases r : u=0
      · have l : 4^4≤4^k := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have := h2 (by omega)
      omega
    intro e'
    have h := h2 (by
      by_cases x' : u=0
      · have eq : F x-3*k=0 := by omega
        rw [eq,show F 0=0 by simp [F,s_zero]] at e'
        omega
      omega)
    have m : 3*k ≤ F x := by
      by_cases z : F x < 3*k
      · rw [show F x-3*k=0 by omega,show F 0=0 by simp [F,s_zero]] at e'
        omega
      omega
    have r := upperSpec (x := F x-3*k) (y := u-1) (by omega) (by omega)
    have l := h3 (by omega)
    have d := upperSpec (x := F (F x-3*k)+1-3*k) (y := w-1) (by omega) (by omega)
    omega

theorem shortWidth (m a b : Nat) (h : allN (fun j => decide (hint m j ≤ 4^a)) (3*b) = true) :
    ∀ j<3*b, hint m j ≤ 4^a := fun j hj => of_decide_eq_true (allN_spec h j hj)

theorem longWidth (m a b : Nat) (h : 6 ≤ a) : ∀ j<3*b, hint m j ≤ 4^a := by
  intro j _
  have := Nat.mod_lt (m >>> (12*j)) (by decide : 0<4096)
  have p : 4^6 ≤ 4^a := Nat.pow_le_pow_right (by decide) h
  unfold hint
  omega

end Quaternary
