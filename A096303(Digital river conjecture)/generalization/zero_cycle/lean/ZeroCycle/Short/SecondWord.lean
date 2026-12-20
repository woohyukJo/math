import ZeroCycle.Short.FirstWord
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem digitScale {k x : Nat} (hk : 10000≤k) (hx : x≤2*(D*k)) :
    8*R.s x ≤ D*k := by
  have a := R.huge (k/8-1) (by omega)
  have q := Nat.mul_lt_mul_of_pos_left (by omega : 2*k<b^(k/8-1)) R.pos
  rw [Nat.mul_comm b (b^(k/8-1)),← Nat.pow_succ,show (k/8-1).succ=k/8 by omega] at q
  have p := Nat.mul_le_mul_right (2*k) (show D≤b by rw [R.base];omega)
  rw [Nat.mul_left_comm D] at p
  have d := R.lowDigits (k/8) x (by omega)
  have l := Nat.mul_le_mul_left D (by omega : 8*(k/8)≤k)
  rw [Nat.mul_left_comm D] at l
  omega

variable {R} {k M U H V J : Nat} {v : Nat → Int}

theorem Track.watch (h : R.Track k M U v) (hk : 10000≤k) (hm : M=D*b^k)
    (u : 2*U≤2*(D*k)+k)
    (init : v 0=M ∨ 2*v 0+(b^(k-1):Nat)≤2*(M:Int)) :
    ∃ i≤M, (i:Int)≤v i ∧ 2*v i+(b^(k-1):Nat)≤2*(M:Int) := by
  have a := R.linearGrowth k (by omega)
  have d := R.low
  have l := Nat.mul_le_mul_left D (Nat.le_of_lt a)
  rw [Nat.mul_add,Nat.mul_left_comm D 16 k] at l
  have p := Nat.mul_le_mul_right (b^k) d
  have q := R.pow_mono (by omega : k-1≤k)
  have km := Nat.mul_le_mul_right k d
  by_cases e : v 0=M
  · obtain ⟨r,t⟩ := h.reset 0 (by omega) (by omega)
    rw [Nat.zero_add] at r t
    exact ⟨1,by omega,by omega,by omega⟩
  by_cases g : 0 ≤ v 0
  · exact ⟨0,by omega,by omega,by omega⟩
  have step := h.above 0 (by omega) (by omega)
  rw [R.s_zero,Nat.zero_add] at step
  by_cases ok : 0 ≤ v 1
  · have ph := h.phase 1 (by omega)
    by_cases z : v 1<1
    · have := ph.symm.step (by omega)
      omega
    exact ⟨1,by omega,by omega,by omega⟩
  have s := h.above 1 (by omega) (by omega)
  rw [R.small 1 R.nontriv,show 1+1=2 by rfl] at s
  have := h.lower 0 (by omega)
  have t := R.digitScale hk (x:=(-1-v 0).toNat) (by omega)
  unfold F at step
  have t' := R.digitScale hk (x:=(-1-v 1).toNat) (by omega)
  unfold F at s
  exact ⟨2,by omega,by omega,by omega⟩

theorem Track.secondEnd (h : R.Track k M U v) (z : R.Size k H V J)
    (hk : 10000≤k) (hm : M=D*b^k)
    (u : 2*U≤2*(D*k)+k)
    (init : v 0=M ∨ 2*v 0+(b^(k-1):Nat)≤2*(M:Int)) : v M=M ∨ v M≤V := by
  obtain ⟨i,hi,l,w⟩ := h.watch hk hm u init
  obtain ⟨j,hj,r,g⟩ := h.forced hm (Nat.le_refl _) hi l
  have d := R.low
  have a := R.linearGrowth k (by omega)
  have m := Nat.mul_le_mul_left D (Nat.le_of_lt a)
  rw [Nat.mul_add,Nat.mul_left_comm D 16 k] at m
  have q := Nat.mul_le_mul_right (b^k) d
  have p := R.pow_mono (by omega : k-1≤k)
  let L := D*k+2*D+1
  have grow (t : Nat) (ht : i≤t) (hu : t≤M) :
      2*v t+(b^(k-1):Nat)≤2*(M:Int)+2*((L*t:Nat):Int) := by
    induction ht with
    | refl => omega
    | @step t ht ih =>
      have f := ih (by omega)
      rw [Nat.mul_succ,Nat.succ_eq_add_one]
      by_cases out : v t<0 ∨ (M:Int)≤v t
      · have := (h.restart t hu out).1
        omega
      have e := h.diag t hu (by omega) (by omega)
      have s := R.digitUnder (d:=D) (k:=k) (x:=(v t).toNat) (by rw [R.base];omega) (by omega)
      unfold F L at *
      omega
  have late : J≤j := by
    by_cases early : j<J
    · have bound := grow j hj r
      have e := Nat.mul_le_mul_left L (show j≤J+R.startup+5 by omega)
      have t := z.delay
      change 4*(J+R.startup+5)*L≤_ at t
      rw [Nat.mul_assoc,Nat.mul_comm (J+R.startup+5) L] at t
      have f := R.powStrict (by omega : k-3<k-1)
      omega
    omega
  exact h.lateEnd z j late r (.inr g)

end ZeroCycle.Short.Radix
