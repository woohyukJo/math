import Classification.General.WidePivot
import Classification.General.WordStay

/-!
Attachment up to P-6b². A high carry can skip many clocks but never
the last cut of the argument. All constants are independent of the
cycle, and the cutoff of the initial time interval is 12b²+1.
-/
namespace Classification.General.WideTrack
open ExitEval

variable {b h s t k Y start : Nat} {A p : Int} {U x : Nat → Int}

def clock (b : Nat) := 12*b^2+1

theorem ends_before (hb : 128 ≤ b) (high : b+4 ≤ k) (uk : k < h)
    (div : b^k ∣ Y) (less : Y < b^h) (cut : s+6*b^2=b^h) : Y+20*b < s := by
  have space := Nat.le_of_dvd (by omega : 0 < b^h-Y)
    (Nat.dvd_sub (Nat.pow_dvd_pow b (Nat.le_of_lt uk)) div)
  have le := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 3 ≤ k)
  have large : 20*b ≤ b^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
  have plenty : 8*b^2 ≤ b^3 := by
    rw [Nat.pow_succ' (n:=2)]
    exact Nat.mul_le_mul_right _ (by omega)
  have := Nat.pow_pos (n:=2) (by omega : 0 < b)
  omega

theorem restore (hb : 128 ≤ b) (cost : -(↑(b/4:Nat):Int) ≤ A)
    (law : WideRecover.Law b A) (w : Good b A p U) (deep : 4 ≤ h)
    (cut : s+6*b^2=b^h) (miss : Miss b A (b^h) start x)
    (l : start ≤ t) (u : t < s) (norm : Chart.Normal b A ⟨t,x t⟩ p)
    (pos : 0 ≤ x t) (le : U t ≤ x t+↑(b^2 : Nat))
    (fail : x (t+1)+↑(b^2 : Nat) < U (t+1)) :
    ∃ j, t < j ∧ j < s ∧ U j ≤ x j+↑(b^2 : Nat) ∧
      ∀ i, t ≤ i → i ≤ j → 0 ≤ x i := by
  have small := miss.1 t l (by omega)
  have step := miss.2 t l (by omega) pos
  obtain ⟨k,Y,high,lt,div,exactK,before,near,over,fit,loss⟩ :=
    lost_pivot hb cost w norm pos le step fail deep small
  have room := ends_before hb high lt div (by omega) cut
  obtain ⟨j,el,eu,entry,live⟩ := law high div exactK before near over fit loss
    (fun i li ui => miss.2 i (by omega) (by omega))
  have := w.upper j
  exact ⟨j,by omega,by omega,by omega,live⟩

theorem keep_to_cut (hb : 128 ≤ b) (cost : -(↑(b/4:Nat):Int) ≤ A)
    (law : WideRecover.Law b A) (w : Good b A p U) (deep : 4 ≤ h)
    (cut : s+6*b^2=b^h) (miss : Miss b A (b^h) start x) (le : start ≤ s)
    (norm : Chart.Normal b A ⟨start,x start⟩ p)
    (pos : 0 ≤ x start) (init : U start ≤ x start+↑(b^2 : Nat))
    (initial : ∀ j, start ≤ j → j < clock b → 0 ≤ x j) :
    (∀ j, start ≤ j → j ≤ s → 0 ≤ x j) ∧ U s ≤ x s+↑(b^2 : Nat) := by
  let attached (t : Nat) := (∀ j, start ≤ j → j ≤ t → 0 ≤ x j) ∧ U t ≤ x t+↑(b^2 : Nat)
  have root : attached start := ⟨fun j l u => by rwa [show j=start by omega],init⟩
  apply LowerWord.arrive (Good:=attached) le root
  intro t lo live data
  obtain ⟨positive,tracked⟩ := data
  by_cases fits : U (t+1) ≤ x (t+1)+↑(b^2 : Nat)
  · refine ⟨t+1,by omega,live,?_,fits⟩
    intro j l u
    by_cases earlier : j ≤ t
    · exact positive _ l earlier
    by_cases short : j < clock b
    · exact initial _ l short
    have := w.lower j
    rw [show t+1=j by omega] at fits
    unfold clock at short
    omega
  have normal := phase_at (by omega) miss lo (by omega) positive norm
  obtain ⟨u,lt,ul,ok,present⟩ := restore hb cost law w deep cut miss lo live normal
    (positive _ lo (Nat.le_refl _)) tracked (by omega)
  refine ⟨u,lt,by omega,?_,ok⟩
  intro j l h
  by_cases old : j ≤ t
  · exact positive _ l old
  exact present _ (by omega) h

end Classification.General.WideTrack
