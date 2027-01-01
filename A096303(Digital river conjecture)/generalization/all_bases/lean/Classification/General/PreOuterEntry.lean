import Classification.General.PreOuterPeak

/-! On the last h inputs before the reset words a positive excess drains, and a new one starts at height at most twice the inner digit budget. -/
namespace Classification.General.Physical.Pre.Outer
open Launch Matched GroupTiming SiteTiming

variable {r : Obstruction.Row} {D : Requests.Data}
  {b H h L v j q i t T K N g m k n w s u d C : Nat} {A p : Int}
  {X : Nat → Int} {x : Nat → Nat} {allow : Int → Prop}

structure Room (b H h K : Nat) : Prop where
  base : 128 ≤ b
  large : 10 ≤ H
  deep : H+4 ≤ h
  upper : h ≤ 2*b^H
  fit : K ≤ h
  cost : 8*((b-1)*H)+K+10*b ≤ (b-1)*h

theorem prepare (hb : 128 ≤ b) (strip : Scale.Strip b H h)
    (hh : K+10 ≤ H) (budget : 1000*(H+2)*b ≤ b^H) : Room b H h K := by
  have w := strip.weight hb
  have f := strip.after
  have eq := strip.balance
  unfold Scale.level at eq
  have high := Nat.mul_le_mul_right H (Nat.sub_le b 1)
  have l := Nat.le_mul_of_pos_left H (by omega : 0 < b)
  have span := Nat.mul_le_mul_right (b^H) (by omega : b-4 ≤ b-1)
  rw [Nat.mul_assoc,Nat.mul_comm (H+2),Nat.mul_add,Nat.mul_two] at budget
  refine ⟨hb,by omega,?_,?_,by omega,by omega⟩
  · by_cases early : h < H+4
    · have short := Nat.mul_le_mul (Nat.sub_le b 1) (Nat.le_of_lt early)
      rw [Nat.mul_add] at short
      omega
    omega
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < b-1)
  rw [Nat.mul_left_comm]
  have := Nat.le_mul_of_pos_left (b^H) (by omega : 0 < b-1)
  omega

theorem Room.near (R : Room b H h K) (G : Grid b H h q v) :
    (v+1)*b^H+h+1 ≤ b^(H+2) ∧ b^(H+2) ≤ b^(h-2) := by
  have hb := R.base
  have := R.upper
  have := G.last
  have pos := Nat.pow_pos (n:=H) (by omega : 0 < b)
  have bound := Nat.mul_le_mul_right (b^H) (show v+1+3 ≤ b*b by
    have := Nat.mul_le_mul_right b hb
    omega)
  rw [Nat.add_mul,Nat.mul_assoc b,← Nat.pow_succ',← Nat.pow_succ'] at bound
  change (v+1)*b^H+3*b^H ≤ b^(H+2) at bound
  exact ⟨by omega,Nat.pow_le_pow_right (by omega) (by have := R.deep;omega)⟩

theorem Room.charge (R : Room b H h K) (G : Grid b H h q v)
    (first : origin b H h q v ≤ t+h) (last : t ≤ origin b H h q v) :
    (b-1)*h ≤ digits b t + (b-1)*(H+3) := by
  have hb := R.base
  have base : 2 ≤ b := by omega
  have big := R.deep
  have near := R.near G
  have clock := G.close
  rw [cut,Nat.succ_mul q] at clock
  have range := Nat.pow_le_pow_right (by omega : 0 < b) (show h-2 ≤ h-1 by omega)
  let y := (v+1)*b^H + (origin b H h q v - t)
  have ahead : t+y+1=q*b^(h-1)+b^(h-1) := by unfold y; omega
  have ysize : y ≤ (v+1)*b^H+h := by unfold y;omega
  have price := digits_power_bound base (by omega : y < b^(H+2))
  have sum := digits_complement base (h-1) y (by omega)
  have head := digits_prefix base q (h-1) (b^(h-1)-1-y) (by omega)
  rw [show q*b^(h-1)+(b^(h-1)-1-y)=t by omega] at head
  rw [show (b-1)*h=(b-1)*(h-1)+(b-1) by rw [← Nat.mul_succ,show (h-1).succ=h by omega]]
  rw [Nat.mul_succ (b-1) (H+2)]
  omega

theorem Room.lowDigits (R : Room b H h K) {z : Nat} (bound : z ≤ K*h) :
    digits b z ≤ 3*((b-1)*H) := by
  have hb := R.base
  have hl := R.large
  have base : 2 ≤ b := by omega
  have x := Nat.le_trans bound (Nat.mul_le_mul R.fit (Nat.le_refl _))
  have enough := Nat.mul_le_mul R.upper R.upper
  rw [Nat.mul_mul_mul_comm,← Nat.pow_add] at enough
  have slack := Nat.mul_lt_mul_of_pos_right (by omega : 2*2 < b)
    (Nat.pow_pos (n:=H+H) (by omega : 0 < b))
  rw [← Nat.pow_succ'] at slack
  have := digits_power_bound base (Nat.lt_of_le_of_lt (Nat.le_trans x enough) slack)
  rw [Nat.mul_succ,Nat.mul_add] at this
  have := Nat.le_mul_of_pos_right (b-1) (by omega : 0 < H)
  omega

theorem Room.initial (R : Room b H h K) (G : Grid b H h q v)
    (late : T+b^(h-2)<cut b h q)
    (run : Free b h A allow X T (b^h)) (price : A ≤ 2*(b:Int))
    (cap : ∀ t, T ≤ t → t < cut b h q → (X t).toNat ≤ K*h) :
    X (origin b H h q v) ≤ ↑(2*((b-1)*H):Nat) := by
  let s := origin b H h q v
  have head := G.close
  have endAt := G.room
  have near := R.near G
  have start : T+h ≤ s := by unfold s;omega
  have finish : s < cut b h q := by unfold s;omega
  have bill := R.cost
  have hb := R.base
  have := Nat.mul_le_mul_left (b-1) R.large
  have enough (i : Nat) (hi : i ≤ h) :
      X (s-h+i) ≤ ↑(2*((b-1)*H)+K*(h-i):Nat) := by
    induction i with
    | zero =>
      have := cap (s-h) (by omega) (by omega)
      rw [Nat.add_zero,Nat.sub_zero]
      omega
    | succ i ih =>
      have prev := ih (by omega)
      let t := s-h+i
      have ht : T ≤ t := by unfold t;omega
      have last : t < s := by unfold t;omega
      have high := R.lowDigits (cap t ht (by omega))
      have step := run.steps t ht (by omega)
      have k : K*(h-i) = K*(h-(i+1))+K := by
        rw [← Nat.mul_succ,show (h-(i+1)).succ=h-i by omega]
      rw [← Nat.add_assoc]
      change X (t+1) ≤ _
      change X t ≤ _ at prev
      simp only [Chart.raw,Chart.positive,Chart.negative] at step
      have mass : (b-1)*(H+3)=(b-1)*H+(b-1)*3 := Nat.mul_add _ _ _
      split at step
      · have := R.charge G (by change s ≤ t+h; unfold t;omega) (Nat.le_of_lt last)
        omega
      have := R.charge G (t:=t+1) (by change s ≤ t+1+h; unfold t;omega) last
      omega
  simpa only [Nat.sub_add_cancel (by omega : h ≤ s),Nat.sub_self,Nat.mul_zero,Nat.add_zero]
    using enough h (Nat.le_refl _)

end Classification.General.Physical.Pre.Outer
