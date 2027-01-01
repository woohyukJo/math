import Classification.General.PreFastPath

/-! Recurrent powers select one fixed generating rotation at
arbitrarily high orders. A full period fits into each sufficiently
long affine family. -/
namespace Classification.General.PreFast

private theorem bounded_collision (m : Nat) (f : Nat → Nat) (hf : ∀ i ≤ m, f i < m) :
    ∃ i j, i < j ∧ j ≤ m ∧ f i = f j := by
  induction m generalizing f with
  | zero => have := hf 0 (Nat.le_refl _); omega
  | succ m ih =>
    by_cases hit : ∃ i ≤ m, f i = f (m+1)
    · obtain ⟨i, hi, same⟩ := hit
      exact ⟨i, m+1, by omega, Nat.le_refl _, same⟩
    have miss (i : Nat) (hi : i ≤ m) : f i ≠ f (m+1) := fun he => hit ⟨i, hi, he⟩
    let g := fun i => if f i = m then f (m+1) else f i
    have bound (i : Nat) (hi : i ≤ m) : g i < m := by
      have := hf i (by omega)
      have := hf (m+1) (Nat.le_refl _)
      have := miss i hi
      unfold g
      split <;> omega
    obtain ⟨i, j, hij, hj, he⟩ := ih g bound
    have := miss i (by omega)
    have := miss j hj
    refine ⟨i, j, hij, by omega, ?_⟩
    unfold g at he
    split at he <;> split at he <;> omega


variable {b m A V I D : Nat}

def Recurs (b m I D : Nat) :=
  8 ≤ I ∧ ∀ j ≥ I, ∃ k, j ≤ k ∧ k ≤ j+D ∧ b^k%m=b^I%m

theorem recurring_from (b R₀ : Nat) (pos : 0 < m) : ∃ I≥R₀, ∃ D, Recurs b m I D := by
  obtain ⟨u,v,lt,_,eq⟩ := bounded_collision m (fun j => b^(R₀+8+j)%m)
    (fun _ _ => Nat.mod_lt _ pos)
  let I := R₀+8+u
  let D := v-u
  have order : 0 < D := by unfold D; omega
  have base : b^(I+D)%m=b^I%m := by
    rw [show I+D=R₀+8+v by unfold I D; omega]
    exact eq.symm
  have all (n : Nat) : b^(I+n*D)%m=b^I%m := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,show I+(n*D+D)=I+n*D+D by omega,Nat.pow_add _ _ D,
        ← Nat.mod_mul_mod,ih,Nat.mod_mul_mod,← Nat.pow_add,base]
  refine ⟨I,by unfold I; omega,D,by unfold I; omega,?_⟩
  intro j large
  let n := (j-I)/D
  have x : n*D ≤ j-I := Nat.div_mul_le_self _ _
  have y : j-I < (n+1)*D := (Nat.div_lt_iff_lt_mul order).mp (Nat.lt_succ_self _)
  rw [Nat.succ_mul] at y
  exact ⟨_,by rw [Nat.succ_mul n]; omega,by rw [Nat.succ_mul n]; omega,all (n+1)⟩

theorem recurring (b : Nat) (pos : 0 < m) : ∃ I D, Recurs b m I D := by
  obtain ⟨I,_,D,rot⟩ := recurring_from b 0 pos
  exact ⟨I,D,rot⟩

theorem Recurs.choose (recurs : Recurs b m I D) (hb : 2 ≤ b)
    (low : I ≤ V) (large : (b-1)*(D+1) ≤ V) (size : (b-1)*(4*V) ≤ A) :
    ∃ k v, 4*V ≤ k ∧ b^k%m=b^I%m ∧ 3*V ≤ v ∧ v ≤ 4*V ∧ (b-1)*k=A+v := by
  have pos : 0 < b-1 := by omega
  let j := (A+3*V)/(b-1)
  have left : 4*V ≤ j := (Nat.le_div_iff_mul_le pos).mpr (by rw [Nat.mul_comm]; omega)
  have start : (b-1)*j ≤ A+3*V := Nat.mul_div_le _ _
  have last : A+3*V < (b-1)*(j+1) := by
    rw [Nat.mul_comm (b-1)]
    exact (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  obtain ⟨k,l,u,eq⟩ := recurs.2 (j+1) (by omega)
  have lt := Nat.mul_le_mul_left (b-1) l
  have top := Nat.mul_le_mul_left (b-1) u
  rw [show j+1+D=j+(D+1) by omega,Nat.mul_add] at top
  exact ⟨k,(b-1)*k-A,by omega,eq,by omega,by omega,by omega⟩

end Classification.General.PreFast
