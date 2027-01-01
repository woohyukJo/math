import Classification.General.PreHighRestore

/-!
The high-price passage follows from the largest low representative
of the cycle. All checked groups on that cycle use the same barrier.
The cutoff is five and the starting height can be any nonnegative
integer. The hit can be taken by clock q*b^h+1.
-/
namespace Classification.General.PreHigh

open Matched

variable {r : Obstruction.Row} {a t i q h : Nat} {p : Int} {x : Nat → Int}

def Good (b a t : Nat) (x : Nat → Int) := Safe b a t (x t) ∧ ∀ j ≤ t, 0 ≤ x j

theorem tag_at (hb : 2 ≤ r.b) (good : Good r.b a t x)
    (norm : Chart.Normal r.b a ⟨0,x 0⟩ p)
    (steps : ∀ j, j < t → 0 ≤ x j → x (j+1) = Chart.positive r.b a j (x j).toNat) :
    Chart.Normal r.b a ⟨t,x t⟩ p := by
  have run : ExactPortion r.b a 0 t (fun j => (x j).toNat) := by
    intro j _ u
    rw [Int.toNat_of_nonneg (good.2 _ u)]
    exact steps j u (good.2 _ (Nat.le_of_lt u))
  have eq := run.phase hb (p:=p)
    (by rw [Int.toNat_of_nonneg (good.2 0 (Nat.zero_le _))]; exact norm)
    t (Nat.zero_le _) (Nat.le_refl _)
  rwa [Int.toNat_of_nonneg (good.2 t (Nat.le_refl _))] at eq

theorem advance {L : Nat} (hr : Ceiling r L) (hb : 128 ≤ r.b)
    (price : L+3 ≤ a) (cap : a ≤ r.b)
    (ok : Group r i p) (norm : Chart.Normal r.b a ⟨0,x 0⟩ p)
    (small : q < r.b) (early : t < q*r.b^h) (good : Good r.b a t x)
    (miss : x t < ↑(q*r.b^(h+1) : Nat))
    (steps : ∀ j, j ≤ q*r.b^h → 0 ≤ x j → x (j+1) = Chart.positive r.b a j (x j).toNat) :
    ∃ u, t < u ∧ u ≤ q*r.b^h ∧ Good r.b a u x := by
  have pos := good.2 t (Nat.le_refl _)
  have step := steps t (by omega) pos
  by_cases safe : Safe r.b a (t+1) (x (t+1))
  · have live : 0 ≤ x (t+1) := by
      by_cases head : t = 0
      · rw [Chart.positive,head,digits_zero] at step
        rw [head]
        omega
      have hi := Nat.le_mul_of_pos_right r.b (by omega : 0 < t)
      rw [Safe,Nat.mul_succ] at safe
      omega
    refine ⟨t+1,by omega,early,safe,?_⟩
    intro j l
    by_cases eq : j=t+1
    · rwa [eq]
    exact good.2 j (by omega)
  have high : t < (x t).toNat/r.b := by
    apply Nat.lt_of_not_ge
    intro le
    have tag := tag_at (by omega : 2 ≤ r.b) good norm (fun j u => steps _ (by omega))
    exact safe (ordinary hr hb price cap ok tag good.1 pos step le)
  obtain ⟨k,T,watch,start,span,above,_,limit⟩ := broken hb (by omega) high step safe
  have lt : T < q*r.b^h := by
    apply Nat.lt_of_mul_lt_mul_left (a:=r.b)
    rw [Nat.mul_left_comm,← Nat.pow_succ',Nat.succ_eq_add_one]
    omega
  have room := watch.room small lt
  have quarter := hr.quarter
  have fall : Drop r.b k T t a x :=
    ⟨watch,by omega,start,span,limit,fun j _ u => steps j (by omega)⟩
  obtain ⟨s,l,u,restored,live⟩ := fall.restore
  refine ⟨s,l,by omega,restored,?_⟩
  intro j le
  by_cases old : j ≤ t
  · exact good.2 j old
  exact live j (by omega) le

theorem reach {L : Nat} (hr : Ceiling r L) (hb : 128 ≤ r.b)
    (price : L+3 ≤ a) (cap : a ≤ r.b)
    (ok : Group r i p) (norm : Chart.Normal r.b a ⟨0,x 0⟩ p)
    (large : 5 ≤ h) (pos : 1 ≤ q) (small : q < r.b) (init : 0 ≤ x 0)
    (steps : ∀ j, j ≤ q*r.b^h → 0 ≤ x j → x (j+1) = Chart.positive r.b a j (x j).toNat) :
    ∃ t ≤ q*r.b^h+1, (↑(q*r.b^(h+1) : Nat):Int) ≤ x t ∧ ∀ j < t, 0 ≤ x j := by
  have go (i0 : Nat) (l : i0 ≤ q*r.b^h) (good : Good r.b a i0 x) :
      ∃ t ≤ q*r.b^h+1, (↑(q*r.b^(h+1) : Nat):Int) ≤ x t ∧ ∀ j < t, 0 ≤ x j := by
    generalize len : q*r.b^h-i0 = n
    induction n using Nat.strongRecOn generalizing i0 with
    | ind n ih =>
      by_cases hit : (↑(q*r.b^(h+1) : Nat):Int) ≤ x i0
      · exact ⟨i0,by omega,hit,fun j u => good.2 _ (by omega)⟩
      have miss := Int.lt_of_not_ge hit
      by_cases finished : i0=q*r.b^h
      · have safe := good.1
        have raw : Barrier.Safe r.b a x i0 := by
          unfold Barrier.Safe
          unfold Safe at safe
          omega
        have above := good.2 i0 (Nat.le_refl _)
        have last := Barrier.final_step (h:=h+1) (by omega : 11 ≤ r.b) pos small
          (by omega) (by rwa [Nat.add_sub_cancel]) above miss raw (by
            have := steps i0 l above
            unfold Chart.positive at this
            omega)
        exact ⟨i0+1,by omega,last,fun j u => good.2 _ (by omega)⟩
      obtain ⟨v,lt,le,ok'⟩ := advance hr hb price cap ok norm small (by omega) good miss steps
      exact ih (q*r.b^h-v) (by omega) v le ok' rfl
  exact go 0 (Nat.zero_le _) ⟨by rw [Safe,Nat.mul_zero]; omega,
    fun j hj => by rwa [show j=0 by omega]⟩

/-- Every coefficient in the requested high range gives Fast. -/
theorem fast {L : Nat} (hr : Ceiling r L) (hb : 128 ≤ r.b)
    (low : L+3 ≤ a) (high : a ≤ (r.b+1)/2+8) (i : Nat) :
    Physical.Pre.Fast r.b a (Group r i) := by
  refine ⟨5,0,?_⟩
  intro h large q qpos small p x ok norm init steps
  have space : q*r.b^h+1 ≤ (q+1)*r.b^h := by
    rw [Nat.succ_mul]
    have := Nat.pow_pos (n:=h) (by omega : 0 < r.b)
    omega
  obtain ⟨t,l,hit,_⟩ := reach hr hb low (by omega) ok norm large qpos small init
    (fun j u => steps _ (by omega))
  exact ⟨t,by omega,hit⟩

/-- The phase-free high-price barrier covers the remaining prices. -/
theorem fast_of_ceiling {L : Nat} (hr : Ceiling r L) (hb : 128 ≤ r.b)
    (low : L+3 ≤ a) (i : Nat) : Physical.Pre.Fast r.b a (Group r i) := by
  by_cases high : a ≤ (r.b+1)/2+8
  · exact fast hr hb low high i
  have margin : Reverse.margin r.b ≤ a := by unfold Reverse.margin; omega
  refine ⟨5,0,?_⟩
  intro h large q qpos small p x _ _ init steps
  have space : q*r.b^h+1 ≤ (q+1)*r.b^h := by
    rw [Nat.succ_mul]
    have := Nat.pow_pos (n:=h) (by omega : 0 < r.b)
    omega
  have move (j : Nat) (_ : 0 ≤ j) (time : j ≤ q*r.b^(h+1-1)) (pos : 0 ≤ x j)
      (_ : x j < ↑(q*r.b^(h+1) : Nat)) :
      x j + digits r.b (x j).toNat + a - digits r.b j ≤ x (j+1) := by
    rw [Nat.add_sub_cancel] at time
    rw [steps _ (by omega) pos,Chart.positive,Int.toNat_of_nonneg pos]
    exact Int.le_refl _
  obtain ⟨t,_,before,hit,_⟩ := Barrier.speed (by omega : 11 ≤ r.b) margin qpos small
    (by omega : 6 ≤ h+1) (by decide : 0 ≤ 2) init move
  rw [Nat.add_sub_cancel] at before
  exact ⟨t,by omega,hit⟩

theorem fast_of_ge (hr : r ∈ Obstruction.rows) (hb : 128 ≤ r.b)
    (low : PreTail.low r+3 ≤ a) (i : Nat) : Physical.Pre.Fast r.b a (Group r i) :=
  fast_of_ceiling (checked_ceiling hr) hb low i

end Classification.General.PreHigh
