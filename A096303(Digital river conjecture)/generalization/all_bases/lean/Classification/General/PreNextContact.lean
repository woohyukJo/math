import Classification.General.PreNextLocal

/-! The first hit of a signed launch is controlled by the ordinary
window on its final nonnegative portion. Only a hit at the deadline
needs a separate one-step overshoot bound. -/
namespace Classification.General.PreNext

variable {b a k T W m u t : Nat} {allow : Int → Prop}
  {p : Int} {z : Nat → Int}

private theorem last_entry {h : Nat} (start : z 0 ≤ ↑h)
    (fresh : ∀ j < t, z j < 0 → z (j+1) ≤ ↑h) (high : 0 ≤ z t) :
    ∃ i ≤ t, z i ≤ ↑h ∧ ∀ j, i ≤ j → j ≤ t → 0 ≤ z j := by
  induction t with
  | zero => exact ⟨0,Nat.le_refl _,start,fun j _ top => by rwa [show j=0 by omega]⟩
  | succ t ih =>
    by_cases neg : z t < 0
    · exact ⟨t+1,Nat.le_refl _,fresh t (by omega) neg,
        fun j l u => by rwa [show j=t+1 by omega]⟩
    obtain ⟨i,l,init,live⟩ := ih (fun j le => fresh j (by omega)) (by omega)
    refine ⟨i,by omega,init,?_⟩
    intro j lj uj
    by_cases final : j=t+1
    · rwa [final]
    exact live j lj (by omega)

private theorem rise (hb : 2 ≤ b) (order : m ≤ k+2) (run : Run b m a u z)
    (lt : t < u) (low : z t < ↑(b^(k+1):Nat)) :
    z (t+1) ≤ max 0 (z t)+↑(jump b a k) ∧
    (z t < 0 → z (t+1) ≤ ↑(jump b a k)) := by
  have hw := Nat.mul_le_mul_left (b-1) (show m ≤ k+3 by omega)
  have hu := Nat.mul_le_mul_left (b-1) (show k+1 ≤ k+3 by omega)
  have := Nat.pow_pos (n:=k+1) (by omega : 0 < b)
  have dig := digits_power_bound hb (by omega : (z t).toNat < b^(k+1))
  rw [run _ lt,step,jump]
  split
  · unfold Chart.positive
    omega
  omega

namespace Stage
variable (s : Stage b a allow T W k)
include s

theorem hit (order : m ≤ k+2)
    (start : z 0 ≤ ↑((k+1)*(k+1):Nat)) (ok : allow p) (norm : Chart.Normal b a ⟨0,z 0⟩ p)
    (run : Run b m a t z) (time : t ≤ b^k)
    (before : ∀ j < t, z j < ↑(b^(k+1):Nat)) (endpt : ↑(b^(k+1):Nat) ≤ z t) :
    b^k-t ≤ T ∧ z t ≤ ↑(b^(k+1):Nat)+↑W+↑(jump b a k) := by
  have sizes := s.sizes
  have pos : 0 < t := by
    by_cases eq : t=0
    · rw [eq] at endpt
      omega
    omega
  by_cases exactTime : t=b^k
  · have ht : t-1 < t := by omega
    have step := rise s.hb order run ht (before _ ht)
    rw [Nat.sub_add_cancel pos] at step
    have := before _ ht
    omega
  obtain ⟨i,li,init,live⟩ := last_entry start (fun j l neg => by
    have := (rise s.hb order run l (before j l)).2 neg
    omega) (by omega : 0 ≤ z t)
  have first : i < t := by
    by_cases eq : i=t
    · rw [eq] at init
      omega
    omega
  have top : BeforeTop b a (b^(k+1)) i t (nat z) :=
    ⟨run.ordinary (Nat.le_refl _) live,fun j _ u => by have := before j u; unfold nat; omega⟩
  have label := run.portion s.hb norm (Nat.le_refl _) live
  have stop : t < b^(k+1-1) := by rw [Nat.add_sub_cancel]; omega
  have law := s.window first stop (by unfold nat; omega) top (s.stable _ ok) label
    (by unfold nat; omega)
  rw [Nat.add_sub_cancel] at law
  unfold nat at law
  omega

end Stage
end Classification.General.PreNext
