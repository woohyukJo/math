import Ternary.Kernel
namespace Ternary.Base

/-- Periodic supersolution for the nonfinal 81-step blocks. The packed
    14-bit entries are hints, verified by band_ok below. -/
def cap (i : Nat) : Nat :=
  (93709048032401328018282587090729065753929042756004680331390364996085615424875794986547159391217725028764223978711374229985302075487814791537892579588791862755924106217992275239687258296871265305562449968298103322109328176332312526827558699851252239803376861283100693751006072637067666087010475730150997681558750178303603861660314522224466359 >>> (14*(i%81))) % 16384

def band (j : Nat) :=
  decide (4096 ≤ cap j) && decide (cap j ≤ 6636) &&
    allN (fun d => decide (cap (j+1)-d+ds (cap (j+1)-d) ≤ cap j+1+ds j)) 19

theorem band_ok : allN band 81 = true := by decide +kernel

theorem cap_mod (i : Nat) : cap (i%81) = cap i := by simp [cap]
theorem cap_next (i : Nat) : cap (i%81+1) = cap (i+1) := by
  unfold cap
  rw [show (i%81+1)%81 = (i+1)%81 by omega]

theorem band_spec (i : Nat) :
    4096 ≤ cap i ∧ cap i ≤ 6636 ∧
      ∀ d < 19, cap (i+1)-d+s (cap (i+1)-d) ≤ cap i+1+s (i%81) := by
  have h := allN_spec band_ok (i%81) (by omega)
  simp only [band, Bool.and_eq_true, decide_eq_true_eq, cap_mod, cap_next] at h
  refine ⟨h.1.1,h.1.2,fun d hd => ?_⟩
  simpa only [ds_eq,decide_eq_true_eq] using allN_spec h.2 d hd

theorem guard (i : Nat) (hi : 19683 ≤ i) (x : Nat) (hx : x ≤ cap (i+1)) :
    x+s x ≤ cap i + s i := by
  have b := band_spec (i+1)
  have c := band_spec i
  have h := s_prefix (i/81) 4 (i%81) (by change i%81 < 81; omega)
  rw [show 3^4 = 81 by decide, show i/81*81 + i%81 = i by omega] at h
  have e := s_pos (i/81) (by omega)
  have f := c.2.2 0 (by decide)
  simp only [Nat.sub_zero] at f
  by_cases hnear : cap (i+1)-x < 19
  · have w := c.2.2 _ hnear
    rw [show cap (i+1)-(cap (i+1)-x)=x by omega] at w
    omega
  have w := s_le_of_lt_pow 9 x (by change x < 19683; omega)
  omega

theorem propagate (a n : Nat) (ha : 19683 ≤ a) (hn : a+n ≤ 3^546)
    (y : Int) (hl : -1094 ≤ y) (hu : y ≤ cap (a+n)) :
    -1094 ≤ run 2187 0 a n y ∧ run 2187 0 a n y ≤ cap a := by
  induction n generalizing y with
  | zero => exact ⟨hl,hu⟩
  | succ n ih =>
    rw [← Nat.add_assoc] at hu hn
    rw [run]
    have h := guard (a+n) (by omega) y.toNat (by omega)
    have b := band_spec (a+n)
    have c := s_le_of_lt_pow 546 (a+n) hn
    have d := s_le_of_lt_pow 7 (-1-y).toNat (by change _ < 2187; omega)
    apply ih (by omega)
    all_goals unfold update; rw [Nat.add_zero]; split <;> omega

end Ternary.Base
