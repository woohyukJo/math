import Classification.General.PreShortSeven

/-!
The weak passage requirement for q = 2 through 7 already follows from
the passage test at g. Move the origin to clock Q = H/b and add (q−1)H
to the states. The time digit increases by one and the state digit by
q−1. Neither prefix can generate a carry before the required crossing.
-/
namespace Classification.General.PreShort

open Matched

variable {b g K : Nat} {d : Int} {allow : Int → Prop}

theorem Input.force (src : Input b g K d allow) :
    ∃ N, ∀ l ≥ N, ∀ q, 2 ≤ q → q ≤ 7 → Force b l g q allow := by
  have hb := src.base
  have hb' : 2 ≤ b := by omega
  obtain ⟨N,M,pass⟩ := src.pass
  refine ⟨N+M+10,?_⟩
  rintro (_|k) hk
  · omega
  intro q low high s x p early _ run ok phase miss
  let Q := b^k
  let H := b^(k+1)
  let Y := (q-1)*H
  let a := b-9+(q-1)
  have one : 1 ≤ Q := Nat.pow_pos (by omega)
  have start : s ≤ Q := by omega
  have width : b*Q = H := Nat.pow_succ'.symm
  have short : Q < H := Nat.pow_lt_pow_succ hb'
  have fit : 1 ≤ a ∧ a < b ∧ a+2 < b := by unfold a; omega
  have room : Q+(a+1)*Q < H := by
    have := Nat.mul_lt_mul_of_pos_right fit.2.2 one
    rw [Nat.succ_mul (a+1)] at this
    omega
  have state : Y+pivot b (k+1) = a*H := by
    unfold Y pivot a H
    rw [Nat.add_mul,Nat.add_comm]
  have noCarry (t : Nat) (hl : Q ≤ t) (hu : t < H) :
      digits b t = digits b Q + digits b (t-Q) := by
    have e := top_digit hb' (by omega : 1 ≤ k+1) (by omega : 1 < b)
      (t := t) (by rw [Nat.add_sub_cancel,Nat.one_mul]; exact hl) hu
    rwa [Nat.add_sub_cancel,Nat.one_mul] at e
  obtain ⟨seg,tag⟩ := WidePrice.strip (Y := 0) hb' (run.restrict start (Nat.le_refl _))
    (phase.restrict start (Nat.le_refl _)) (Nat.le_refl Q) (Nat.le_of_lt short)
    (fun _ _ _ => Nat.zero_le _) noCarry (by intro; simp [digits_zero])
  have eq : coefficient b (↑g+q) Q 0 = ↑g+q-1 := by
    unfold coefficient Q
    rw [digits_zero, WidePrice.digit_one hb']
    omega
  rw [Nat.sub_self,eq] at seg tag
  have lifted (j : Nat) (h : j < H-Q) : Y+drop Q 0 x j < a*H := by
    rw [← state,drop,Nat.sub_zero]
    exact Nat.add_lt_add_left (miss (Q+j) (by omega) (by change Q+j < H; omega)) _
  have tall : a*H < b^(k+1+1) := by
    rw [Nat.pow_succ' (n := k+1)]
    exact Nat.mul_lt_mul_of_pos_right fit.2.1 (Nat.pow_pos (by omega))
  obtain ⟨moved,norm⟩ := WidePrice.add_head hb' seg tag
    (fun j _ h => Nat.lt_trans (lifted j h) tall) (q-1) (show Y=(q-1)*b^(k+1) from rfl)
    (by omega)
  have lower : (g : Int)+q-1-↑(q-1 : Nat) = ↑g := by omega
  rw [lower] at moved norm
  let y := fun j => (↑(Y+drop Q 0 x j) : Int)
  have enough : (M : Int) ≤ y 0 := by
    have large : k+1 < H := pow_grows hb' _
    have : H ≤ Y := Nat.le_mul_of_pos_left _ (by omega : 0 < q-1)
    unfold y
    omega
  have label := src.rot k (by omega) Q (Nat.dvd_refl _) p ok
  have step (j : Nat) (hj : j < (a+1)*Q) (_ : 0 ≤ y j) :
      y (j+1) = Chart.positive b g j (y j).toNat := by
    unfold y
    rw [Int.toNat_ofNat]
    exact moved j (Nat.zero_le _) (by change j < H-Q; omega)
  obtain ⟨j,hj,hit⟩ := pass k (by omega) a fit.1 fit.2.1 _ y label
    (norm 0 (Nat.le_refl _) (Nat.zero_le _)) enough step
  have prior := lifted j (by change j ≤ (a+1)*Q at hj; omega)
  change ↑(a*H) ≤ (↑(Y+drop Q 0 x j) : Int) at hit
  omega

end Classification.General.PreShort
