import Classification.General.WordStay

/-!
The clock cutoff I may be chosen uniformly on all signed groups.
At small initial clocks the word begins below zero. A sufficiently
large entry at any clock through I covers the cost of every remaining
input in that initial interval. -/
namespace Classification.General.LowerWord
open ExitEval

variable {J : Job} {b h s i t η I : Nat} {p : Int} {x : Nat → Int}

def buffer (J : Job) (I : Nat) := I*(I+J.b)+I+J.allowance

theorem warm (mem : J ∈ roster) (size : buffer J I ≤ x t)
    (steps : ∀ j, t ≤ j → j < s → 0 ≤ x j →
      x (j+1) = Chart.positive J.b (J.a+η) j (x j).toNat) :
    ∀ j, t ≤ j → j ≤ I → j ≤ s → 0 ≤ x j := by
  have hb := base mem
  have low := (setup mem).1
  have big : (↑(I*(I+J.b) : Nat) : Int) ≤ x t := by unfold buffer at size; omega
  have bound (j : Nat) (l : t ≤ j) (stop : j ≤ I) (u : j ≤ s) :
      (↑((I-j)*(I+J.b) : Nat) : Int) ≤ x j := by
    induction j with
    | zero => rw [Nat.sub_zero,show 0=t by omega]; exact big
    | succ j ih =>
      by_cases first : j+1=t
      · have := Nat.mul_le_mul_right (I+J.b) (Nat.sub_le I (j+1))
        rw [← first] at big
        omega
      have prev := ih (by omega) (by omega) (by omega)
      have move := steps j (by omega) u (by omega)
      have cost := PeakWord.digit_translate (b:=J.b) (by omega) 0 j
      rw [Nat.zero_add,digits_zero] at cost
      have eq : (I-j)*(I+J.b) = (I-(j+1))*(I+J.b)+(I+J.b) := by
        rw [← Nat.succ_mul,show (I-(j+1)).succ=I-j by omega]
      unfold Chart.positive at move
      omega
  intro j l stop u
  have := bound j l stop u
  omega

theorem cut_bound (mem : J ∈ roster) (idx : i%J.groups=J.g)
    (deep : 4 ≤ h) (cut : s+J.b^3=J.b^h) :
    -↑(J.b^3 : Nat) ≤ J.offset (atIndex J i s) := by
  obtain ⟨pos,full,_,div,short⟩ := spacing mem
  have factor := Nat.dvd_trans short (Nat.pow_dvd_pow J.b (by omega : 3 ≤ h))
  have divides : J.stride ∣ s := by
    rw [← cut] at factor
    have := Nat.dvd_sub factor short
    rwa [Nat.add_sub_cancel] at this
  have valid : atIndex J i s % J.stride = J.g%J.stride := by
    rw [atIndex,Nat.mod_mod_of_dvd _ (Nat.dvd_trans div full),
      ← Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd divides,Nat.zero_add,← idx,
      Nat.mod_mod_of_dvd _ div]
  exact (middle_bounds mem (Nat.mod_lt _ pos) valid).2.1

theorem follow (mem : J ∈ roster) (test : check J = true)
    (idx : i%J.groups=J.g) (deep : 4 ≤ h) (cut : s+J.b^3=J.b^h)
    (shift : η < J.b) (law : Repair J η p)
    (clock : J.b^5+J.b ≤ I) (time : t ≤ I) (endtime : I < s)
    (pos : 0 ≤ x t) (enter : t ≤ 1 ∨ (buffer J I : Int) ≤ x t)
    (norm : Chart.Normal J.b (J.a+η) ⟨t,x t⟩ p)
    (initial : Chart.Normal J.b J.a ⟨0,entryAt J i 0⟩ p)
    (below : ∀ j, t ≤ j → j ≤ s → x j < ↑(J.b^h : Nat))
    (steps : ∀ j, t ≤ j → j < s → 0 ≤ x j →
      x (j+1) = Chart.positive J.b (J.a+η) j (x j).toNat) :
    (x t < buffer J I ∧ ∃ j, t ≤ j ∧ j+1 < I ∧ 0 ≤ x j ∧ x (j+1) < 0) ∨
    ((∀ j, t ≤ j → j ≤ s → 0 ≤ x j) ∧
      (s:Int)+J.offset (atIndex J i s) ≤ x s+η) := by
  by_cases early : ∃ j, t ≤ j ∧ j+1 < I ∧ 0 ≤ x j ∧ x (j+1) < 0
  · left
    refine ⟨?_,early⟩
    apply Int.lt_of_not_ge
    intro large
    obtain ⟨j,l,u,_,neg⟩ := early
    have := warm mem large steps (j+1) (by omega) (by omega) (by omega)
    omega
  right
  have positive (j : Nat) (l : t ≤ j) (u : j < I) (inside : j ≤ s) : 0 ≤ x j := by
    induction j with
    | zero => rwa [show 0=t by omega]
    | succ j ih =>
      by_cases eq : j+1=t
      · rwa [eq]
      have prev := ih (by omega) (by omega) (by omega)
      exact Int.le_of_not_gt fun bad => early ⟨j,by omega,u,prev,bad⟩
  obtain ⟨_,f,_,same,last,path⟩ := route mem test idx deep cut
  have labels := sequence_phase mem initial same path
  have hb := base mem
  have beginAt : f t ≤ x t+η := by
    have edge := path t (Nat.zero_le _) (by omega)
    rcases enter with short|high
    · have data := setup mem
      have wide := Nat.mul_le_mul_right J.b data.2.2.2.2.2.2.1
      rw [Nat.one_mul] at wide
      have delay : 1 ≤ J.delay := by unfold Job.delay; omega
      have slot := Nat.pow_le_pow_right (by omega : 0 < J.b) (by decide : 3 ≤ 4)
      have := edge.reset (Nat.dvd_zero _) (Nat.zero_le _) (by omega) (by omega)
      omega
    have := edge.start_bound.1
    unfold buffer at high
    omega
  have terminal : (s:Int) < f s+↑(J.b^5 : Nat) := by
    have := cut_bound mem idx deep cut
    have large : J.b^3 < J.b^5 := by
      have next := Nat.mul_lt_mul_of_pos_right (by omega : 1 < J.b)
        (Nat.pow_pos (n:=3) (by omega : 0 < J.b))
      rw [Nat.one_mul,width] at next
      exact Nat.lt_of_lt_of_le next
        (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 5))
    omega
  obtain ⟨safe,result⟩ := stay mem deep cut shift law clock (by omega : t ≤ s)
    norm pos beginAt positive below steps (fun j => path j (Nat.zero_le _)) labels terminal
  exact ⟨safe,by rwa [last] at result⟩

end Classification.General.LowerWord
