import Classification.Seven.Defs

namespace Classification.Seven

/-- Store the signed height relative to C with a bias of 100. The
    negative branch borrows from C, exposing m digits of complement. -/
private def credit49 (m c v : Nat) :=
  v+c+(if v<100 then 6*m else dig (v-100))

private def cost49 (t v : Nat) :=
  dig t+(if v<100 then 1+dig (99-v) else 0)

private def run49 (m c : Nat) : Nat → Nat → Nat → Bool
  | 0,_,v => decide (149≤v)
  | n+1,t,v =>
    decide (149≤v) ||
    (decide (100≤7^m+v) && decide (cost49 t v≤credit49 m c v) &&
      run49 m c n (t+1) (credit49 m c v-cost49 t v))

private def test49 (c : Nat) := (List.range 4).all fun k =>
  let m := k+2
  (List.range (cap m+1)).all fun r =>
    let p := (r+2+5*c)%6
    !(decide (p=2 ∨ p=4)) || run49 m c 49 0 (99-r)

set_option maxHeartbeats 5000000 in
private theorem verified49 : test49 1=true ∧ test49 2=true := by
  decide +kernel

variable {c C m x v n t : Nat}

private theorem valid49 (g : run49 m c n t v=true) : 100≤7^m+v := by
  have : 0<7^m := R.pow_pos _
  cases n with
  | zero => rw [run49,decide_eq_true_eq] at g;omega
  | succ =>
    rw [run49,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,decide_eq_true_eq] at g
    omega

private theorem upper49 (bd : Boundary C m) (lt : v<49) :
    R.s (C+v)=R.s C+dig v := by
  obtain ⟨q,h⟩ := bd.align
  have big : 49≤7^m := R.pow_mono bd.order
  have l : R.s (q*7^m+v)=R.s q+R.s v := R.prefixSum _ m _ (by change v<7^m;omega)
  have z : R.s (q*7^m+0)=R.s q+R.s 0 := R.prefixSum _ m _ (R.pow_pos _)
  rw [Nat.add_zero,R.s_zero,Nat.add_zero] at z
  rw [h,Nat.mul_comm (7^m),l,z,digEq v (by omega)]

private theorem lower49 (bd : Boundary C m) (lt : v<7^m) (tiny : v<100) :
    R.s (C-1-v)+dig v+1=R.s C+6*m := by
  obtain ⟨q,h⟩ := bd.align
  have pos := bd.pos
  have nz : 0<q := by
    apply Nat.pos_of_ne_zero
    intro e;rw [e,Nat.mul_zero] at h;omega
  have eq : C=(q-1)*7^m+7^m := by
    rw [← Nat.succ_mul,show (q-1).succ=q by omega,Nat.mul_comm];exact h
  have both (z : Nat) (lim : z<7^m) : R.s (C-1-z)+R.s z=R.s (q-1)+6*m := by
    have s : R.s (7^m-1-z)+R.s z=6*m := R.complement m z lim
    have f : R.s ((q-1)*7^m+(7^m-1-z))=R.s (q-1)+R.s (7^m-1-z) :=
      R.prefixSum _ m _ (by change _<7^m;omega)
    rw [show C-1-z=(q-1)*7^m+(7^m-1-z) by omega,f,Nat.add_assoc,s]
  have d := both 0 (R.pow_pos _)
  rw [Nat.sub_zero,R.s_zero,Nat.add_zero] at d
  rw [← digEq v (by omega),both v lt,← d]
  exact bd.drop

private theorem sound49 (bd : Boundary C m) (time : t+n=49)
    (eq : x+100=C+v) (g : run49 m c n t v=true) :
    ∃ j y, j≤C+49 ∧ C+49≤y ∧ Path c (C+t) x j y := by
  induction n generalizing t v x with
  | zero =>
    rw [run49,decide_eq_true_eq] at g
    exact ⟨_,_,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases done : 149≤v
    · exact ⟨_,_,by omega,by omega,.refl _ _⟩
    simp only [run49,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨fit,safe⟩,more⟩ := g.resolve_left done
    let w := credit49 m c v-cost49 t v
    have room := Nat.le_of_dvd bd.pos bd.align
    have valid : 100≤7^m+w := valid49 more
    let y := C+w-100
    have link : y+100=C+w := by unfold y;omega
    have update : y+R.s (C+t)=x+R.s x+c := by
      have clk := upper49 bd (by omega : t<49)
      unfold w credit49 cost49 at link
      unfold credit49 cost49 at safe
      by_cases neg : v<100
      · have d := lower49 bd (by omega : 99-v<7^m) (by omega)
        rw [show C-1-(99-v)=x by omega] at d
        simp only [if_pos neg] at link safe
        omega
      have d := upper49 bd (by omega : v-100<49)
      rw [show C+(v-100)=x by omega] at d
      simp only [if_neg neg] at link safe
      omega
    obtain ⟨j,z,lim,top,path⟩ := ih (by omega : t+1+n=49) link more
    exact ⟨j,z,lim,top,.step update path⟩

theorem shortReturn {c C m x : Nat} (mode : Mode c) (bd : Boundary C m)
    (sm : m≤5) (tag : Tagged c 0 C x) (low : C≤x+1+cap m) (neg : x<C) :
    ∃ j y, j≤C+49 ∧ C+49≤y ∧ Path c C x j y := by
  have g : test49 c=true := by
    rcases mode with rfl|rfl
    · exact verified49.1
    exact verified49.2
  have order := bd.order
  have small : cap m≤99 := by
    unfold cap;repeat' first | omega | split
  let r := C-1-x
  have seen : (r+2+5*c)%6=2 ∨ (r+2+5*c)%6=4 := by
    unfold Tagged phase at tag
    unfold r;omega
  simp only [test49,List.all_eq_true,List.mem_range] at g
  have pass := g (m-2) (by omega)
  rw [Nat.sub_add_cancel order] at pass
  have test := pass r (by unfold r;omega)
  rw [decide_eq_true seen] at test
  exact sound49 bd (by decide : 0+49=49) (by unfold r;omega : x+100=C+(99-r)) test

end Classification.Seven
