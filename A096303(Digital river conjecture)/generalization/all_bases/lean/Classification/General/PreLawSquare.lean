import Classification.General.PreLawMean

/-! Pairwise orthogonality suffices to average the bias of any bounded test. -/
namespace Classification.General.PreNearby

variable {b m n e B k s U H i j N M : Nat} {A : Int} {f g h : Nat → Int}

def vec (X : Nat → Nat → Int) (n v : Nat) := total (fun i => X i v) n

def noise (X : Nat → Nat → Int) (n v : Nat) :=
  vec X n v*vec X n v-total (fun i => X i v*X i v) n

structure Orth (D : Nat) (X : Nat → Nat → Int) : Prop where
  bound : ∀ i v, (X i v).natAbs ≤ D
  cancel : ∀ i j, i < j → Tiny (fun v => X i v*X j v)

variable {D : Nat} {X : Nat → Nat → Int}

theorem Orth.square (h : Orth D X) (n : Nat) : Tiny (noise X n) := by
  induction n with
  | zero => exact Close.same (f:=fun _ => 0) (g:=fun _ => 0) (fun _ => rfl)
  | succ n ih =>
    have cross := Tiny.sum (n:=n) (fun i v => X i v*X n v) (fun i l => h.cancel i n l)
    apply (ih.add (cross.scale 2)).eq
    intro v
    have sum : total (fun i => X i v*X n v) n = X n v*vec X n v := by
      rw [vec,← total.mul]
      exact total.congr (fun _ _ => Int.mul_comm _ _)
    rw [sum,Int.mul_comm (X n v),show (2:Int)=1+1 by decide,Int.add_mul 1 1,Int.one_mul]
    unfold noise vec
    simp only [total]
    rw [Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_comm (X n v)]
    omega

theorem Orth.energy (h : Orth D X) (n : Nat) :
    ∃ N, ∀ x t, N ≤ t → mass (fun v => vec X n v*vec X n v) x t ≤
      (t:Int)*(↑(n*(D*D):Nat)+1) := by
  obtain ⟨N,ok⟩ := h.square n 1
  refine ⟨N,?_⟩
  intro x t ht
  have low := ok x t ht
  unfold noise at low
  rw [Nat.one_mul, mass.sub] at low
  have diag (v : Nat) :
      total (fun i => X i v*X i v) n ≤ ↑(n*(D*D):Nat) := by
    rw [Int.ofNat_mul,← total.const]
    apply total.mono
    intro i _
    have b := Nat.mul_le_mul (h.bound i v) (h.bound i v)
    rw [← Int.natAbs_mul] at b
    omega
  have max := total.mono (n:=t) (fun j _ => diag (x+j))
  rw [total.const] at max
  simp only [mass] at *
  rw [Int.mul_add,Int.mul_one]
  omega

theorem square_pos (z : Int) : 0 ≤ z*z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  have hn : 0 ≤ -z := by omega
  simpa only [Int.neg_mul_neg] using Int.mul_nonneg hn hn

private theorem sq (z : Int) (q : Nat) :
    (q:Int)*z.natAbs ≤ z*z+↑(q*q:Nat) := by
  have bound : q*z.natAbs ≤ z.natAbs*z.natAbs+q*q := by
    by_cases l : q ≤ z.natAbs
    · exact Nat.le_trans (Nat.mul_le_mul_right _ l) (Nat.le_add_right _ _)
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_not_ge l)) (Nat.le_add_left _ _)
  have pos := square_pos z
  rw [← Int.natAbs_mul] at bound
  rw [← Int.ofNat_mul]
  omega

theorem dot (X f : Nat → Int) (lim : ∀ x, (f x).natAbs ≤ M) (x t R : Nat) :
    (R:Int)*(mass (fun v => f v*X v) x t).natAbs ≤
      ↑M*(mass (fun v => X v*X v) x t+↑t*↑(R*R:Nat)) := by
  have abs : (mass (fun v => f v*X v) x t).natAbs ≤
      (total (fun i => ↑((f (x+i)*X (x+i)).natAbs)) t : Int) := by
    induction t with
    | zero => simp [mass,total]
    | succ t ih =>
      simp only [mass] at *
      simp only [total]
      have := Int.natAbs_add_le (total (fun i => f (x+i)*X (x+i)) t) (f (x+t)*X (x+t))
      omega
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left abs (Int.ofNat_nonneg R))
  unfold mass
  rw [← total.mul,← total.const (↑(R*R:Nat):Int) t,← total.add,← total.mul]
  apply total.mono
  intro i _
  rw [Int.natAbs_mul,Int.ofNat_mul,Int.mul_left_comm]
  have w := sq (X (x+i)) R
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left w (Int.ofNat_nonneg _))
    (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (lim _))
      (Int.add_nonneg (square_pos _) (Int.ofNat_nonneg _)))

end Classification.General.PreNearby
