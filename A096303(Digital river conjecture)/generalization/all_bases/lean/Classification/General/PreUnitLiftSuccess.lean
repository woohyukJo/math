import Classification.General.PreUnitLiftLaw
import Classification.General.PreSurvive

/-! A finite path entering a mark generates successful continuations
without any relation between the first marked order and a later
power used in the prefix argument. -/
namespace Classification.General.PreUnitLift
open PreUnitRecord

variable {b lo t k q L U N : Nat} {a : Int} {allow : Int → Prop}
  {P : PreTerminal.Mark → Prop} {c : PreTerminal.Mark} {x : Nat → Nat}

theorem marked (h : Fixed b a allow L U N P)
    (stages : ∀ j ≥ N, Stage b a allow L U j)
    (hk : N ≤ k) (pos : 1 ≤ q) (top : q ≤ b) (pc : P c)
    (seen : Seen b k q x t c) : SuccessAt b a t (x t) := by
  let f := PreSurvive.prolong b t a (fun j => (x j:Int))
  have start : f t = ↑(x t) := PreSurvive.agree (Nat.le_refl _)
  have point : Point b k q f t c := by
    obtain ⟨clock,state⟩ := seen
    exact ⟨clock,by omega⟩
  have steps (j : Nat) (l : t ≤ j) : f (j+1) = Chart.positive b a j (f j).toNat := by
    unfold f
    rw [PreSurvive.prolong,if_neg (Nat.not_lt.mpr l)]
  obtain ⟨H,_,endpt⟩ := h.endpoints stages
  intro m
  let n := H+k+m
  have hb := (stages k hk).hb
  obtain ⟨live,high⟩ := endpt n (by unfold n; omega) hk (by unfold n; omega) pos top
    (by omega : 1 ≤ b) (Nat.le_refl _) (fun _ => top) pc point
    (fun j l _ _ => steps j l)
  refine ⟨n+1,by unfold n; omega,fun j => (f j).toNat,by dsimp only; rw [start,Int.toNat_ofNat],?_,?_⟩
  · intro j l u
    rw [Nat.pow_succ'] at u
    rw [Int.toNat_of_nonneg (live (j+1) (by omega) u),steps j l]
  dsimp only
  rw [Nat.pow_succ']
  have large := Nat.mul_le_mul_right (b^n) (by omega : b ≤ 2*(b-1))
  rw [Nat.mul_assoc] at large
  omega

theorem of_record (h : Fixed b a allow L U N P)
    (stages : ∀ j ≥ N, Stage b a allow L U j)
    (hk : N ≤ k) (pos : 1 ≤ q) (top : q ≤ b) (pc : P c)
    (ord : lo ≤ t) (path : ExactPortion b a lo t x)
    (seen : Seen b k q x t c) : SuccessAt b a lo (x lo) :=
  pull (stages k hk).hb ord path (marked h stages hk pos top pc seen)

end Classification.General.PreUnitLift
