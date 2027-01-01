import Classification.General.RadixRingSingle

/-! At a downward change of spacing the previous edge cannot be as long as the shorter spacing. The threshold 256 removes the small endpoint exceptions. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

theorem square_bound (s : Nat) (low : 9≤s) : (2*s+1)*(2*s+1)≤2^s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le low
  clear low
  induction k with
  | zero => decide
  | succ k ih =>
    let t := 2*(9+k)+1
    change t*t≤2^(9+k) at ih
    have le := Nat.mul_le_mul_right t (by unfold t;omega : 6≤t)
    rw [show 2*(9+k.succ)+1=t+2 by unfold t;omega,Nat.add_mul,Nat.mul_add,
      Nat.mul_two,Nat.mul_add 2,← Nat.add_assoc 9 k 1,Nat.pow_succ]
    have : 19≤t := by unfold t;omega
    omega

theorem short_drop (D u v d s : Nat) (hb : 256≤D)
    (pos : 0<u) (small : v<D) (mass : 2^d*u=D+v) (after : D<2^s*v)
    (lower : 2≤s) (desc : s<d) (step : v≤u+2*d)
    (prev : 2^s∣D+u) : False := by
  have more : u<v := by
    apply Nat.lt_of_not_ge
    intro low
    have eq := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0<2) desc) low
    rw [Nat.pow_succ',Nat.mul_assoc] at eq
    omega
  have next : 2^s∣D+v := by
    rw [← mass]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ (Nat.le_of_lt desc)) _
  have cost := Nat.le_of_dvd (by omega : 0<D+v-(D+u)) (Nat.dvd_sub next prev)
  have lim : 2^s≤2*d := by omega
  have d8 : d≤8 := by
    apply Nat.le_of_not_gt
    intro big
    have vlim : v≤(2*d+1)*u := by
      have := Nat.le_mul_of_pos_right (2*d) pos
      rw [Nat.succ_mul];omega
    have a := Nat.mul_le_mul_right v (by omega : 2^s+1≤2*d+1)
    have b := Nat.mul_le_mul_left (2*d+1) vlim
    have c := Nat.mul_le_mul_right u (square_bound d big)
    rw [Nat.succ_mul (2^s)] at a
    rw [← Nat.mul_assoc] at b
    omega
  have s4 : s≤4 := by
    apply Nat.le_of_not_gt;intro too
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 5≤s)
    rw [show 2^5=32 by rfl] at this;omega
  have large (i : Nat) (le : i≤d) : 2^i*u≤D+v :=
    by rw [← mass];exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) le)
  by_cases two : s=2
  · have := large 3 (by omega)
    rw [show 2^3=8 by rfl] at this
    rw [two,show 2^2=4 by rfl] at after;omega
  by_cases three : s=3
  · rw [three,show 2^3=8 by rfl] at after
    by_cases low : d≤4
    · have := large 4 (by omega)
      rw [show 2^4=16 by rfl] at this;omega
    have := large 5 (by omega)
    rw [show 2^5=32 by rfl] at this;omega
  rw [show s=4 by omega,show 2^4=16 by rfl] at after lim
  rw [show d=8 by omega,show 2^8=256 by rfl] at mass
  omega

end Classification.General.Radix
