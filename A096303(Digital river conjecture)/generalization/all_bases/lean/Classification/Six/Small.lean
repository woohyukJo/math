import Classification.Six.Defs

namespace Classification.Six

/-- Store the signed height relative to C with a bias of 100. The
    negative branch borrows from C, exposing m digits of complement. -/
private def credit36 (m c v : Nat) :=
  v+c+(if v<100 then 5*m else dig (v-100))

private def cost36 (t v : Nat) :=
  dig t+(if v<100 then 1+dig (99-v) else 0)

private def run36 (m c : Nat) : Nat → Nat → Nat → Bool
  | 0,_,v => decide (136≤v)
  | n+1,t,v =>
    decide (136≤v) ||
    (decide (100≤6^m+v) && decide (cost36 t v≤credit36 m c v) &&
      run36 m c n (t+1) (credit36 m c v-cost36 t v))

private def test36 (a c : Nat) := (List.range 6).all fun k =>
  let m := k+2
  (List.range (cap m+1)).all fun r =>
    let p := (r+2+4*c)%5
    !(decide (p=a ∨ p+a=5)) || run36 m c 36 0 (99-r)

set_option maxHeartbeats 5000000 in
private theorem verified36 : test36 1 1=true ∧ test36 1 2=true ∧
    test36 2 2=true ∧ test36 2 3=true := by
  decide +kernel

variable {a c C m x v n t : Nat}

private theorem valid36 (g : run36 m c n t v=true) : 100≤6^m+v := by
  have : 0<6^m := R.pow_pos _
  cases n with
  | zero => rw [run36,decide_eq_true_eq] at g;omega
  | succ =>
    rw [run36,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,decide_eq_true_eq] at g
    omega

private theorem upper36 (bd : Boundary C m) (lt : v<36) :
    R.s (C+v)=R.s C+dig v := by
  obtain ⟨q,h⟩ := bd.align
  have big : 36≤6^m := R.pow_mono bd.order
  have l : R.s (q*6^m+v)=R.s q+R.s v := R.prefixSum _ m _ (by change v<6^m;omega)
  have z : R.s (q*6^m+0)=R.s q+R.s 0 := R.prefixSum _ m _ (R.pow_pos _)
  rw [Nat.add_zero,R.s_zero,Nat.add_zero] at z
  rw [h,Nat.mul_comm (6^m),l,z,digEq v (by omega)]

private theorem lower36 (bd : Boundary C m) (lt : v<6^m) (tiny : v<100) :
    R.s (C-1-v)+dig v+1=R.s C+5*m := by
  obtain ⟨q,h⟩ := bd.align
  have pos := bd.pos
  have nz : 0<q := by
    apply Nat.pos_of_ne_zero
    intro e;rw [e,Nat.mul_zero] at h;omega
  have eq : C=(q-1)*6^m+6^m := by
    rw [← Nat.succ_mul,show (q-1).succ=q by omega,Nat.mul_comm];exact h
  have both (z : Nat) (lim : z<6^m) : R.s (C-1-z)+R.s z=R.s (q-1)+5*m := by
    have s : R.s (6^m-1-z)+R.s z=5*m := R.complement m z lim
    have f : R.s ((q-1)*6^m+(6^m-1-z))=R.s (q-1)+R.s (6^m-1-z) :=
      R.prefixSum _ m _ (by change _<6^m;omega)
    rw [show C-1-z=(q-1)*6^m+(6^m-1-z) by omega,f,Nat.add_assoc,s]
  have d := both 0 (R.pow_pos _)
  rw [Nat.sub_zero,R.s_zero,Nat.add_zero] at d
  rw [← digEq v (by omega),both v lt,← d]
  exact bd.drop

private theorem sound36 (bd : Boundary C m) (time : t+n=36)
    (eq : x+100=C+v) (g : run36 m c n t v=true) :
    ∃ j y, j≤C+36 ∧ C+36≤y ∧ Path c (C+t) x j y := by
  induction n generalizing t v x with
  | zero =>
    rw [run36,decide_eq_true_eq] at g
    exact ⟨_,_,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases done : 136≤v
    · exact ⟨_,_,by omega,by omega,.refl _ _⟩
    simp only [run36,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨fit,safe⟩,more⟩ := g.resolve_left done
    let w := credit36 m c v-cost36 t v
    have room := Nat.le_of_dvd bd.pos bd.align
    have valid : 100≤6^m+w := valid36 more
    let y := C+w-100
    have link : y+100=C+w := by unfold y;omega
    have update : y+R.s (C+t)=x+R.s x+c := by
      have clk := upper36 bd (by omega : t<36)
      unfold w credit36 cost36 at link
      unfold credit36 cost36 at safe
      by_cases neg : v<100
      · have d := lower36 bd (by omega : 99-v<6^m) (by omega)
        rw [show C-1-(99-v)=x by omega] at d
        simp only [if_pos neg] at link safe
        omega
      have d := upper36 bd (by omega : v-100<36)
      rw [show C+(v-100)=x by omega] at d
      simp only [if_neg neg] at link safe
      omega
    obtain ⟨j,z,lim,top,path⟩ := ih (by omega : t+1+n=36) link more
    exact ⟨j,z,lim,top,.step update path⟩

theorem shortReturn {a c C m x : Nat} (mode : Mode a c) (bd : Boundary C m)
    (sm : m≤7) (tag : Tagged a c 0 C x) (low : C≤x+1+cap m) (neg : x<C) :
    ∃ j y, j≤C+36 ∧ C+36≤y ∧ Path c C x j y := by
  have g : test36 a c=true := by
    rcases mode with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
    · exact verified36.1
    · exact verified36.2.1
    · exact verified36.2.2.1
    exact verified36.2.2.2
  have order := bd.order
  have even : 2 ∣ C := Nat.dvd_trans (by decide : 2 ∣ 6^2)
    (Nat.dvd_trans (Nat.pow_dvd_pow _ order) bd.align)
  have small : cap m≤99 := by
    unfold cap
    rw [if_pos (by omega : m≤10)]
    split
    · decide
    split <;> decide
  let r := C-1-x
  have seen : (r+2+4*c)%5=a ∨ (r+2+4*c)%5+a=5 := by
    unfold Tagged phase side at tag
    rw [if_pos (by omega : C%2=0)] at tag
    unfold r;omega
  simp only [test36,List.all_eq_true,List.mem_range] at g
  have pass := g (m-2) (by omega)
  rw [Nat.sub_add_cancel order] at pass
  have test := pass r (by unfold r;omega)
  rw [decide_eq_true seen] at test
  exact sound36 bd (by decide : 0+36=36) (by unfold r;omega : x+100=C+(99-r)) test

end Classification.Six
