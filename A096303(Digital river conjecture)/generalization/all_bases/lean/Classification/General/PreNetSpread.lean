import Classification.General.PreNetWindow
import Classification.General.PreLawRare

/-! Anti-concentration for a sum of shifted digit sums. A long carry in one summand outweighs every possible gain in the others. -/
namespace Classification.General.PreNearby.Spread

variable {b B n m e D i j k H L M N R x y : Nat} {f g : Nat → Int}
  {X Y : Nat → Nat → Int}

def fall (B k : Nat) (P : Nat → Prop) :=
  ∃ xs : List Nat, k*xs.length ≤ B ∧ ∀ t < B, P t → t ∈ xs

variable {r : Nat}

theorem interval (D a R : Nat) (hb : 0 < D) (hd : a+1<D)
    (size : D^(R*R) ∣ B) (F : Nat → Int)
    (step : ∀ i < R*R, ∀ t < B, digit D i t=a → F (t+D^i)<F t)
    (l : Int) (wide : 4*k*(2*M+2)*(D*D+2)<R) :
    fall B k (fun t => (F t-l).natAbs ≤ M) := by
  let e := fun v => if (F v-l).natAbs ≤ M then (1:Int) else 0
  let V := fun v => min (2*(M:Int)+1) (max 0 (F v-l+M+1))
  have lo (v) : (e v-V v).natAbs ≤ 2*M+2 := by unfold V e; split <;> omega
  have hi (v) : (-V v).natAbs ≤ 2*M+2 := by unfold V;omega
  have main := compare (balanced hb size (Nat.lt_of_succ_lt hd)) (balanced hb size hd)
    lo hi wide (fun i h => swap hb (Nat.dvd_trans (Nat.pow_dvd_pow _ h) size) hd
      (fun v hv eq => by
        have := step i h v hv eq
        unfold V e
        split <;> omega))
  rw [← total.sub] at main
  have same (x) : e x-V x- -V x=e x := by omega
  simp only [same] at main
  obtain ⟨xs,count,all⟩ := support (f:=e) (fun v => by unfold e;split <;>simp) 0 B
  simp only [mass,Nat.zero_add] at count
  rw [← count,← Int.ofNat_mul] at main
  refine ⟨xs,Int.ofNat_le.mp main,?_⟩
  intro v l' bad
  apply all v (Nat.zero_le _) (by omega)
  simp [e,bad]

theorem borrow (hb : 2 ≤ b) (h : digit (b^(r+1)) i x = b^r-1) :
    digits b (x+(b^(r+1))^i)+(b-1)*r=digits b x+1 := by
  let w := (r+1)*i
  let d := b^(r+1)
  let m := x/b^w
  let rem := x%b^w
  have pos := Nat.pow_pos (n:=r) (by omega : 0 < b)
  have width : b^r<d := Nat.pow_lt_pow_succ hb
  have eq : m%d=b^r-1 := by unfold m d w;rw [Nat.pow_mul];exact h
  let a := m/d
  have clear : a*d+(b^r-1)=m := by unfold a;rw [Nat.mul_comm,← eq,Nat.div_add_mod]
  have second : a*d+b^r=m+1 := by omega
  have p := digits_prefix hb a (r+1) (b^r-1) (by exact Nat.lt_of_le_of_lt (Nat.sub_le _ 1) width)
  have q := digits_prefix hb a (r+1) _ width
  change digits b (a*d+(b^r-1)) = _ at p
  change digits b (a*d+b^r) = _ at q
  rw [clear] at p
  rw [second,WidePrice.digit_one hb] at q
  have comp := digits_complement hb r 0 pos
  rw [Nat.sub_zero,digits_zero] at comp
  have rest : rem < b^w := Nat.mod_lt _ (Nat.pow_pos (by omega))
  have one := digits_prefix hb m w _ rest
  have two := digits_prefix hb (m+1) w _ rest
  have cut : m*b^w+rem=x := by unfold m rem;rw [Nat.mul_comm,Nat.div_add_mod]
  rw [cut] at one
  rw [Nat.succ_mul,Nat.add_right_comm,cut] at two
  rw [← Nat.pow_mul]
  change digits b (x+b^w)+_ = _
  omega

def score (b n : Nat) (u : Nat → Nat) (t : Nat) :=
  (digits b t:Int)+total (fun i => ↑(digits b (u i+t))) n

theorem spread (hb : 2 ≤ b) (cost : n+2 ≤ r) (D : Nat) (base : D=b^(r+1))
    (size : D^(R*R) ∣ B) (u : Nat → Nat) (l : Int)
    (wide : 4*k*(2*M+2)*(D*D+2)<R) :
    fall B k (fun t => (score b n u t-l).natAbs ≤ M) := by
  subst D
  have pos := Nat.pow_pos (n:=r) (by omega : 0 < b)
  have enough := Nat.le_mul_of_pos_left r (show 0 < b-1 by omega)
  have clear : b^r-1+1<b^(r+1) := by rw [Nat.sub_add_cancel pos];exact Nat.pow_lt_pow_succ hb
  refine interval _ (b^r-1) _ (Nat.pow_pos (by omega)) clear size _ ?_ l wide
  intro i _ t _ hit
  have diff := borrow hb hit
  let v := (b^(r+1))^i
  have low : digits b v = 1 := by unfold v;rw [← Nat.pow_mul,WidePrice.digit_one hb]
  have step (j : Nat) (_ : j<n) : (digits b (u j+(t+v)):Int) ≤ ↑(digits b (u j+t))+1 := by
    have := digits_add_le b (u j+t) v
    rw [← Nat.add_assoc];omega
  have rest := total.mono step
  rw [total.add,total.const,Int.mul_one] at rest
  unfold score
  unfold v at *
  omega

end Classification.General.PreNearby.Spread
