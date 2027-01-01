import Classification.General.PreTagSteps

/-! Two digit-sum collisions. If two inputs differ by a multiple of
D, a suitably chosen carry field identifies their images under F.
The prefix must end in a nonzero digit. -/
namespace Classification.General.PreTag

variable {b u v i j q n : Nat}

/-- Width of a carry field for a pair X-u, X+v. -/
theorem field (hb : 2 ≤ b) (pos : 1 ≤ u) (same : b-1 ∣ u+v) :
    ∃ q, (b-1)*q=F b (u-1)+F b v+2 ∧ u+v < (b-1)*q := by
  have dv : b-1 ∣ F b (u-1)+F b v+2 := by
    apply Nat.dvd_of_mod_eq_zero
    have sMod : (digits b (u-1)+digits b v+1)%(b-1)=0 := by
      rw [← Nat.mod_add_mod,Nat.add_mod (digits b (u-1)),digits_mod hb,digits_mod hb,
        ← Nat.add_mod,Nat.mod_add_mod,show u-1+v+1=u+v by omega,Nat.mod_eq_zero_of_dvd same]
    rw [show F b (u-1)+F b v+2=u+v+(digits b (u-1)+digits b v+1) by unfold F; omega,
      Nat.add_mod,sMod,Nat.mod_eq_zero_of_dvd same,Nat.add_zero,Nat.zero_mod]
  obtain ⟨q,eq⟩ := dv
  exact ⟨q,eq.symm,by unfold F at eq; omega⟩

theorem carry (hb : 2 ≤ b) (pos : 1 ≤ u) (top : 0 < j)
    (suffix : digits b j = digits b (j-1)+1) (left : u ≤ b^q) (right : v < b^q)
    (width : (b-1)*q=F b (u-1)+F b v+2) :
    F b (j*b^q-u)=F b (j*b^q+v) := by
  have size := Nat.le_mul_of_pos_left (b^q) top
  have a := digits_before_boundary hb top q (u-1) (by omega)
  rw [show j*b^q-1-(u-1)=j*b^q-u by omega] at a
  have e := digits_prefix hb j q v right
  unfold F at *
  omega

theorem width_fit (hb : 2 ≤ b) (k : Nat) : (b-1)*k < b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Nat.pow_succ]
    have same : b^k*b=b^k+b^k*(b-1) := by
      rw [Nat.add_comm,← Nat.mul_succ,show (b-1).succ=b by omega]
    have := Nat.le_mul_of_pos_left (b-1) (Nat.pow_pos (n:=k) (by omega : 0 < b))
    omega

theorem dvd_sub_of_mod (eq : i%n=j%n) : n ∣ i-j := by
  have l := Nat.mod_add_div i n
  have r := Nat.mod_add_div j n
  rw [eq] at l
  exact ⟨i/n-j/n,by rw [Nat.mul_sub]; omega⟩

/-- Align the upper argument with the start of a carry field,
without restricting how late the alignment is chosen. -/
private theorem align (hb : 2 ≤ b) (C w N q : Nat) :
    ∃ k ≥ N, ∃ j, 0 < j ∧ digits b j=digits b (j-1)+1 ∧
      j*b^q+w=H b k+C := by
  let V := C+(b-1)*(w+N+2)-(w+1)
  have fit := Nat.le_mul_of_pos_left (w+N+2) (by omega : 0 < b-1)
  have big := Nat.mul_le_mul_left (b-1) (by omega : N ≤ w+N+2)
  have value : V+1+w=C+(b-1)*(w+N+2) := by unfold V; omega
  let j := b*V+1
  have trail : digits b j=digits b V+1 := digits_digit hb V 1 (by omega)
  have below : digits b (j-1)=digits b V := by
    rw [show j-1=b*V by unfold j; omega]
    simpa using digits_digit hb V 0 (by omega)
  have same : (j*b^q+w)%(b-1)=C%(b-1) := by
    rw [← Nat.mod_add_mod,← digits_mod hb (j*b^q),digits_shift hb,trail,Nat.mod_add_mod,
      ← Nat.mod_add_mod,Nat.add_mod (digits b V),digits_mod hb,← Nat.add_mod,
      Nat.mod_add_mod,value,Nat.add_mul_mod_self_left]
  have lower := Nat.le_mul_of_pos_right j (Nat.pow_pos (n:=q) (by omega : 0 < b))
  have extra := Nat.le_mul_of_pos_left V (by omega : 0 < b)
  have room : C+(b-1)*N ≤ j*b^q+w := by unfold j at *; omega
  obtain ⟨k,eq⟩ := dvd_sub_of_mod same
  have high : N ≤ k := Nat.le_of_mul_le_mul_left
    (by omega : (b-1)*N ≤ (b-1)*k) (by omega)
  exact ⟨k,high,j,by unfold j; omega,by omega,by unfold H; omega⟩

def EqualTrial (b C v w N : Nat) := ∃ k ≥ N, ∃ i j,
  i+v=H b k+C ∧ j+w=H b k+C ∧ i < b^(k+1) ∧ j < b^(k+1) ∧ F b i=F b j

private theorem ordered (hb : 2 ≤ b) (C N : Nat) (same : i%(b-1)=j%(b-1))
    (le : j ≤ i) : EqualTrial b C i j N := by
  obtain ⟨M,large⟩ := affine_pow hb (b-1) C
  by_cases eq : j=i
  · subst j
    let k := M+N+i
    have size := Nat.le_mul_of_pos_left k (by omega : 0 < b-1)
    have lt := Nat.lt_of_lt_of_le (large k (by unfold k; omega))
      (Nat.pow_le_pow_right (by omega : 0 < b) (by omega : k ≤ k+1))
    exact ⟨k,by unfold k; omega,H b k+C-i,H b k+C-i,
      by unfold H k at *; omega,by unfold H k at *; omega,
      by unfold H; omega,by unfold H; omega,rfl⟩
  have pos : 1 ≤ i-j := by omega
  obtain ⟨q,width,room⟩ := field (u:=i-j) (v:=0) hb pos (dvd_sub_of_mod same)
  obtain ⟨k,hk,t,top,trail,atTop⟩ := align hb C j (M+N) q
  have cap : i-j < b^q := Nat.lt_trans room (width_fit hb _)
  have hit := carry hb pos top trail (Nat.le_of_lt cap) (by omega) width
  have big := Nat.le_mul_of_pos_left (b^q) top
  have lt := Nat.lt_of_lt_of_le (large k (by omega))
    (Nat.pow_le_pow_right (by omega : 0 < b) (by omega : k ≤ k+1))
  unfold H at atTop
  exact ⟨k,by omega,t*b^q-(i-j),t*b^q,by unfold H; omega,atTop,
    by omega,by omega,hit⟩

theorem equal_trial (hb : 2 ≤ b) (C N : Nat) (same : i%(b-1)=j%(b-1)) :
    EqualTrial b C i j N := by
  rcases Nat.le_total j i with le | le
  · exact ordered hb C N same le
  obtain ⟨k,hk,u,v,a,e,l,r,hit⟩ := ordered hb C N same.symm le
  exact ⟨k,hk,v,u,e,a,r,l,hit.symm⟩

end Classification.General.PreTag
