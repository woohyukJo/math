/-
  A096303, base scale: soundness of the propagation of `DRBaseKernel`: every orbit of eq.
  `signed` from a listed start stays in the propagated list.
-/
import DRBaseKernel
import DRSigned

namespace DR
namespace Cand

theorem encI_inj {a b : Int} (h : encI a = encI b) : a = b := by
  unfold encI at h
  split at h <;> split at h <;> omega

theorem sstepc_eq (t : Nat) (y : Int) : sstepc t y = signedStep 4096 0 t y := by
  unfold sstepc signedStep
  simp only [s2c_eq, Nat.add_zero]
  rfl

theorem memc_sound (y : Int) : ∀ L, memc y L = true → y ∈ L := by
  intro L
  induction L with
  | nil => intro h; simp [memc] at h
  | cons a l ih =>
    intro h
    simp only [memc, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · subst h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem allIn_sound {L M : List Int} (h : allIn L M = true) : ∀ y ∈ L, y ∈ M := by
  intro y hy
  unfold allIn at h
  rw [List.all_eq_true] at h
  exact memc_sound y M (h y hy)

/-- Bitset invariant: every set bit is the code of a listed element. -/
def BitsOk (acc : List Int × Nat) : Prop := ∀ i, acc.2.testBit i = true → ∃ w ∈ acc.1, encI w = i

theorem insc_ok (acc : List Int × Nat) (y : Int) (h : BitsOk acc) :
    BitsOk (insc acc y) ∧ (∀ w ∈ acc.1, w ∈ (insc acc y).1) ∧ y ∈ (insc acc y).1 := by
  unfold insc
  split
  · rename_i hb
    refine ⟨h, fun w hw => hw, ?_⟩
    obtain ⟨w, hw, he⟩ := h _ hb
    rw [← encI_inj he]; exact hw
  · refine ⟨fun i hi => ?_, fun w hw => List.mem_cons_of_mem _ hw, List.mem_cons_self⟩
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hi
    rcases hi with hi | hi
    · obtain ⟨w, hw, he⟩ := h _ hi
      exact ⟨w, List.mem_cons_of_mem _ hw, he⟩
    · exact ⟨y, List.mem_cons_self, hi⟩

theorem foldl_ok (f : Int → Int) : ∀ (L : List Int) (acc : List Int × Nat), BitsOk acc →
    BitsOk (L.foldl (fun acc y => insc acc (f y)) acc) ∧
    (∀ w ∈ acc.1, w ∈ (L.foldl (fun acc y => insc acc (f y)) acc).1) ∧
    (∀ y ∈ L, f y ∈ (L.foldl (fun acc y => insc acc (f y)) acc).1) := by
  intro L
  induction L with
  | nil => intro acc h; exact ⟨h, fun w hw => hw, fun y hy => absurd hy List.not_mem_nil⟩
  | cons a l ih =>
    intro acc h
    obtain ⟨h1, h2, h3⟩ := insc_ok acc (f a) h
    obtain ⟨g1, g2, g3⟩ := ih (insc acc (f a)) h1
    refine ⟨g1, fun w hw => g2 w (h2 w hw), fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with hy | hy
    · subst hy; exact g2 _ h3
    · exact g3 y hy

theorem stepSet_sound (t : Nat) (L : List Int) : ∀ y ∈ L, signedStep 4096 0 t y ∈ stepSet t L := by
  intro y hy
  have h0 : BitsOk (([] : List Int), (0 : Nat)) := by
    intro i hi; simp [Nat.zero_testBit] at hi
  have := (foldl_ok (sstepc t) L _ h0).2.2 y hy
  rw [sstepc_eq] at this
  exact this

theorem segc_sound : ∀ n t (L : List Int), n ≤ t → ∀ y ∈ L, signedSeg 4096 0 (t - n) n y ∈ segc t n L := by
  intro n
  induction n with
  | zero => intro t L _ y hy; exact hy
  | succ n ih =>
    intro t L hn y hy
    have hs := stepSet_sound t L y hy
    simp only [signedSeg]
    rw [show t - (n + 1) + n + 1 = t by omega]
    unfold segc
    split
    · rename_i h; rw [h] at hs; exact absurd hs List.not_mem_nil
    · rename_i a l h
      rw [h] at hs
      have := ih (t - 1) (a :: l) (by omega) _ hs
      rwa [show t - 1 - n = t - (n + 1) by omega] at this

theorem seg_in (t n : Nat) (Lin Lout : List Int) (h : allIn (segc t n Lin) Lout = true) (hn : n ≤ t) :
    ∀ y ∈ Lin, signedSeg 4096 0 (t - n) n y ∈ Lout :=
  fun y hy => allIn_sound h _ (segc_sound n t Lin hn y hy)

theorem seg_chain (lo n : Nat) (P Q R : Int → Prop)
    (h1 : ∀ y, P y → Q (signedSeg 4096 0 lo n y)) (h2 : ∀ y, Q y → R (signedSeg 4096 0 0 lo y)) :
    ∀ y, P y → R (signedSeg 4096 0 0 (lo + n) y) := by
  intro y hy
  rw [signedSeg_split, Nat.zero_add]
  exact h2 _ (h1 y hy)

theorem mem_winA (a n : Nat) (y : Int) : y ∈ winA a n ↔ (a : Int) - 2048 ≤ y ∧ y < (a : Int) + n - 2048 := by
  unfold winA
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    omega
  · intro h
    exact ⟨(y + 2048 - a).toNat, List.mem_range.mpr (by omega), by omega⟩

end Cand
end DR
