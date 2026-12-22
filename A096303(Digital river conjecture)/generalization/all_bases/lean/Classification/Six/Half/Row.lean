import Classification.Six.Half.Hold

namespace Classification.Six.Half

variable {n b c d q t : Nat}

theorem scaled (q n : Nat) : R.s (q*6^n)=R.s q := by
  have e : R.s (q*6^n+0)=R.s q+R.s 0 := R.prefixSum q n _ (R.pow_pos _)
  simpa only [Nat.add_zero,R.s_zero] using e

theorem prior (pos : 0<q) (n : Nat) :
    R.s (q*6^n-1)=R.s (q-1)+5*n := by
  have sz : 0<6^n := R.pow_pos n
  have e : q*6^n=(q-1)*6^n+6^n := by rw [← Nat.succ_mul,show (q-1).succ=q by omega]
  have g : R.s (6^n-1-0)+R.s 0=5*n := R.complement n 0 sz
  rw [Nat.sub_zero,R.s_zero,Nat.add_zero] at g
  rw [e,Nat.add_sub_assoc (by omega : 1≤6^n)]
  exact (R.prefixSum (q-1) n _ (by change 6^n-1<6^n;omega)).trans (by rw [g])

def test (b c d q : Nat) :=
  decide (b≤1 ∧ 0<d ∧ d≤99 ∧ 3≤q ∧ q≤99 ∧ dig q≤36) &&
  decide (dig (d-1)+2≤dig q+c+5*b ∧ dig (d-1)+1≤dig (q-1)+c ∧
     5*b+2+dig d≤dig (q-1)+c) &&
  (List.range d).all fun u => decide (dig (d-1-u)+dig u=dig (d-1))

theorem room (hn : 2≤n) (hb : b≤1) : cap (n+b)<3*6^n := by
  have : 36≤6^n := R.pow_mono hn
  by_cases sm : n≤4
  · unfold cap;repeat' first | omega | split
  have : 300*n+600<6^n := Reverse.growth R n (by omega)
  unfold cap;repeat' first | omega | split

theorem row (hn : 2≤n) (g : test b c d q=true) :
    Level (n+b) c (d*6^n) (q*6^n) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at g
  obtain ⟨⟨⟨hb,hd,dd,hq,qq,small⟩,fall,stay,gain⟩,clock⟩ := g
  have a := digEq d (by omega)
  have u := digEq (d-1) (by omega)
  have e := digEq q (by omega)
  have v := digEq (q-1) (by omega)
  have sz : 36≤6^n := R.pow_mono hn
  refine ⟨by omega,Nat.lt_of_lt_of_le (room hn hb) (Nat.mul_le_mul_right _ hq),?_,?_,?_,?_,?_⟩
  · intro t ht
    let y := t/6^n
    let z := t%6^n
    have l : y<d := (Nat.div_lt_iff_lt_mul (by omega : 0<6^n)).mpr ht
    have f : z<6^n := Nat.mod_lt _ (by omega)
    have w : t=y*6^n+z := by unfold y z;rw [Nat.mul_comm,Nat.div_add_mod]
    have id : d*6^n=(d-1-y)*6^n+y*6^n+6^n := by
      rw [← Nat.add_mul,← Nat.succ_mul,show (d-1-y+y).succ=d by omega]
    have m : R.s (6^n-1-z)+R.s z=5*n := R.complement n z f
    have left : R.s ((d-1-y)*6^n+(6^n-1-z))=R.s (d-1-y)+R.s (6^n-1-z) :=
      R.prefixSum _ n _ (by change 6^n-1-z<6^n;omega)
    have right : R.s (y*6^n+z)=R.s y+R.s z := R.prefixSum _ n _ f
    rw [show d*6^n-1-t=(d-1-y)*6^n+(6^n-1-z) by omega,left,w,right,prior hd]
    have := clock y l
    rw [digEq (d-1-y) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)),digEq y (by omega)]
    omega
  · intro y hy
    rw [scaled]
    by_cases far : q*6^n+36≤y
    · omega
    have h : R.s (q*6^n+(y-q*6^n))=R.s q+R.s (y-q*6^n) :=
      R.prefixSum _ n _ (by change y-q*6^n<6^n;omega)
    rw [Nat.add_sub_of_le hy] at h;omega
  · rw [prior hd,scaled,Nat.mul_add];omega
  · rw [prior hd,prior (by omega : 0<q)];omega
  · rw [scaled,prior (by omega : 0<q),Nat.mul_add];omega

end Classification.Six.Half
