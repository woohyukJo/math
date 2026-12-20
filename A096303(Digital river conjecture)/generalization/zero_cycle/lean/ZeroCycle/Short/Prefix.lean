import ZeroCycle.Short.Last
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def ones : Nat → Nat
  | 0 => 0
  | n+1 => b*ones n+1

theorem onesSpec (n : Nat) : R.s (R.ones n)=n ∧ R.ones n<b^n ∧ n≤R.ones n := by
  induction n with
  | zero => simp [ones,R.s_zero]
  | succ n ih =>
    have a := Nat.mul_le_mul_left b ih.2.1
    rw [Nat.mul_succ] at a
    have := Nat.le_mul_of_pos_left (R.ones n) R.pos
    have := R.large
    rw [ones,R.digit _ _ R.nontriv,Nat.pow_succ,Nat.mul_comm (b^n)]
    omega

theorem iterLower (e x n : Nat) : x≤iter (R.T e) n x := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [iter]
    exact Nat.le_trans (by unfold T F;omega : x≤R.T e x) (ih _)

theorem prefixStep (e P L x : Nat) (hx : x<b^L) :
    R.T e (P*b^L+x)=P*b^L+R.T (e+R.s P) x := by
  unfold T F
  rw [R.prefixSum _ _ _ hx]
  omega

theorem prefixReach {e P L x z : Nat} (h : R.Reaches (e+R.s P) x z) (hz : z<b^L) :
    R.Reaches e (P*b^L+x) (P*b^L+z) := by
  obtain ⟨n,eq⟩ := h
  refine ⟨n,?_⟩
  induction n generalizing x with
  | zero =>
    change x=z at eq
    rw [eq]
    rfl
  | succ n ih =>
    have := R.iterLower (e+R.s P) x (n+1)
    rw [iter,R.prefixStep _ _ _ _ (by omega)]
    exact ih eq

theorem Scene.cover {k h H U J : Nat} (c : R.Scene k h H U J)
    (hc : R.Collapse (D*h) 1) (n e : Nat) (hn : n≤h) (he : e<R.drift h) :
    ∃ Z, ∀ x≤n, (0<e ∨ 0<x) → R.EqD ((x:Int)+e) 0 → R.Reaches e x Z := by
  have a := c.large
  let d := R.drift h
  let L := 2*h+2
  let P := R.ones (d-e)
  let N := P*b^L
  obtain ⟨weight,small,bnd⟩ := R.onesSpec (d-e)
  have pp : 0<P := by unfold P d at *;omega
  have upper : n≤N := by
    have := Nat.le_mul_of_pos_left (b^L) pp
    have := R.grows L
    unfold N L at *
    omega
  have budget : D*(d-e+L)+e ≤ D*(b^h*b^h)+1 := by
    have s := Nat.mul_le_mul_left (b^h) (by omega : 2≤b^h)
    have t : d+L≤b^h*b^h := by unfold d L drift;omega
    have c' := Nat.mul_le_mul_left D t
    have f := Nat.le_mul_of_pos_left e R.dPos
    have w : D*(d-e+L)+D*e=D*(d+L) := by
      rw [← Nat.mul_add,show d-e+L+e=d+L by unfold d;omega]
    omega
  obtain ⟨v,hv,g⟩ := c.common hc
  refine ⟨N+v,?_⟩
  intro x hx hp ph
  have digit (i : Nat) (lt : i<N) : R.s i+e≤D*(b^h*b^h)+1 := by
    have l : i<b^(d-e+L) := by
      rw [Nat.pow_add]
      exact Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_right _ (Nat.le_of_lt small))
    have := R.lowDigits _ _ l
    omega
  obtain ⟨y,hy,t⟩ := R.entry hp (by omega) digit
  have loc : R.Reaches (e+R.s P) y v := by
    rw [show e+R.s P=R.drift h by unfold P;rw [weight];unfold d;omega]
    apply g _ hy
    apply R.localPhase (R.driftPhase (h:=h) (by omega))
    obtain ⟨i,m⟩ := R.zeroReach t ph
    obtain ⟨j,q⟩ := (R.byPower P L).trans (R.digitPhase P)
    have eq : R.s P+e=R.drift h := by unfold P;rw [weight];unfold d;omega
    change (↑(P*b^L+y:Nat):Int)+e=_ at m
    exact ⟨i-j,by rw [Int.mul_sub];omega⟩
  exact R.reachTrans t (R.prefixReach loc hv)

theorem driftCover (n e : Nat) :
    ∃ Z, ∀ x≤n, (0<e ∨ 0<x) → R.EqD ((x:Int)+e) 0 → R.Reaches e x Z := by
  let r := n+e
  let k := R.scale r
  let h := b^k
  have kbig : b^R.B ≤ k := Nat.le_of_lt (R.scaleBig _).1
  have g : 100+r≤k := (R.scaleBig _).2
  have hh : k<h := R.grows _
  obtain ⟨H,U,J,s⟩ := R.towerSize h (by omega)
  have c : R.Scene k h H U J := ⟨kbig,rfl,s⟩
  have a := c.large
  apply Scene.cover R c (R.signed r).2 n e
  · unfold r at *;omega
  unfold drift
  unfold r at *
  omega

theorem claim (e x y : Nat) (hx : 0<e ∨ 0<x) (hy : 0<e ∨ 0<y)
    (px : R.EqD ((x:Int)+e) 0) (py : R.EqD ((y:Int)+e) 0) : R.Meet e x y := by
  obtain ⟨v,h⟩ := R.driftCover (x+y) e
  obtain ⟨i,l⟩ := h x (by omega) hx px
  obtain ⟨j,r⟩ := h y (by omega) hy py
  exact ⟨i,j,l.trans r.symm⟩

end ZeroCycle.Short.Radix
