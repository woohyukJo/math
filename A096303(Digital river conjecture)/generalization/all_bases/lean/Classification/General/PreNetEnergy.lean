import Classification.General.PreLawUniform

/-! A finite version of the second moment estimate. All windows lie in a complete block. -/
namespace Classification.General.PreNearby.Spread

variable {b B n m e D i j k H L M N R x y : Nat} {f g : Nat → Int}
  {X Y : Nat → Nat → Int}

structure Balanced (B D n : Nat) (X : Nat → Nat → Int) : Prop where
  bound : ∀ i < n, ∀ v, (X i v).natAbs ≤ D
  cancel : ∀ i j, i < j → j < n → total (fun v => X i v * X j v) B = 0

theorem Balanced.energy (h : Balanced B D n X) :
    total (fun v => vec X n v*vec X n v) B ≤ (B:Int)*↑(n*(D*D):Nat) := by
  induction n with
  | zero => simp [vec,total,total.const]
  | succ n ih =>
    have prev := ih ⟨fun _ l => h.bound _ (by omega),
      fun _ _ l u => h.cancel _ _ l (by omega)⟩
    have cross : total (fun v => vec X n v*X n v) B = 0 := by
      have expand (v : Nat) : vec X n v*X n v=total (fun i => X i v*X n v) n := by
        rw [Int.mul_comm,vec,← total.mul]; exact total.congr (fun _ _ => Int.mul_comm _ _)
      simp only [expand]
      rw [total.exchange (fun v i => X i v * X n v)]
      have := total.congr (n:=n) (fun i l => h.cancel i n l (Nat.le_refl _))
      rwa [total.const,Int.mul_zero] at this
    have sq : total (fun v => X n v*X n v) B ≤ (B:Int)*↑(D*D:Nat) := by
      rw [← total.const]
      apply total.mono
      intro v _
      have := h.bound n (Nat.le_refl _) v
      have ok := Nat.mul_le_mul this this
      rw [← Int.natAbs_mul] at ok
      omega
    have sum (v) : vec X (n+1) v*vec X (n+1) v =
        vec X n v*vec X n v+(vec X n v*X n v+vec X n v*X n v)+X n v*X n v := by
      rw [show vec X (n+1) v=vec X n v+X n v by rfl,Int.add_mul,Int.mul_add,
        Int.mul_add,Int.mul_comm (X n v)]
      omega
    simp only [sum,total.add,cross,Int.zero_add,Int.add_zero]
    rw [Nat.succ_mul,Int.ofNat_add,Int.mul_add]
    exact Int.add_le_add prev sq

theorem Balanced.test (orth : Balanced B D (R*R) X) (lim : ∀ v, (f v).natAbs ≤ M)
    (large : 4*k*M*(D*D+2)<R) :
    4*k*(total (fun v => f v*vec X (R*R) v) B).natAbs ≤ R*R*B := by
  have q := dot (vec X (R*R)) f lim 0 B R
  simp only [mass,Nat.zero_add] at q
  have tail := Int.mul_le_mul_of_nonneg_left
    (Int.add_le_add_right orth.energy (↑B*↑(R*R:Nat))) (Int.ofNat_nonneg M)
  have bound := Int.le_trans q tail
  have first : R*(total (fun v => f v*vec X (R*R) v) B).natAbs ≤
      M*(B*(R*R*(D*D))+B*(R*R)) := by
    apply Int.ofNat_le.mp
    simp only [Int.ofNat_mul,Int.ofNat_add] at bound ⊢
    exact bound
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < R)
  rw [Nat.mul_left_comm R (4*k)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ first)
  have enough : 4*k*M*(D*D+1) ≤ R := Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Nat.le_of_lt large)
  rw [← Nat.mul_add,show R*R*(D*D)+R*R=R*R*(D*D+1) by rw [Nat.mul_succ]]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right (R*R*B) enough)

theorem average (X : Nat → Nat → Int) (f : Nat → Int) (B n : Nat) :
    total (fun i => total (fun v => (1+X i v)*f v) B) n =
    (n:Int)*total f B+total (fun v => f v*vec X n v) B := by
  rw [total.exchange (fun i v => (1+X i v)*f v),← total.mul,← total.add]
  exact total.congr (fun v _ => vec.mul n v X (f v))

theorem compare (one : Balanced B D (R*R) X) (two : Balanced B D (R*R) Y)
    (low : ∀ v, (f v).natAbs ≤ M) (high : ∀ v, (g v).natAbs ≤ M)
    (large : 4*k*M*(D*D+2)<R)
    (change : ∀ i < R*R, total (fun v => (1+X i v)*f v) B ≤
      total (fun v => (1+Y i v)*g v) B) :
    (k:Int)*(total f B-total g B) ≤ B := by
  have move := total.mono change
  rw [average,average] at move
  have left := one.test low large
  have right := two.test high large
  let n := R*R
  have pos : 0<n := Nat.mul_pos (by omega) (by omega)
  have bound (a : Int) (small : 4*k*a.natAbs ≤ n*B) :
      4*(↑k*a).natAbs ≤ n*B := by
    rw [Int.natAbs_mul,Int.natAbs_ofNat,← Nat.mul_assoc]
    exact small
  have m := Int.mul_le_mul_of_nonneg_left move (Int.ofNat_nonneg k)
  have a := bound _ left
  have c := bound _ right
  apply Int.le_of_mul_le_mul_left _ (Int.ofNat_lt.mpr pos)
  rw [Int.mul_left_comm,Int.mul_sub,Int.mul_sub]
  unfold n at *
  rw [← Int.ofNat_mul]
  rw [Int.mul_add,Int.mul_add] at m
  omega

end Classification.General.PreNearby.Spread
