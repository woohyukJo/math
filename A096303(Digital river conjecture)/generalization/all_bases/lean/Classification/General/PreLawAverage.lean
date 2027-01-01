import Classification.General.PreLawSquare

/-! Transfer invariance from many disjoint carry windows by a second moment bound. -/
namespace Classification.General.PreNearby

variable {b m n e B k s U H i j N M : Nat} {A : Int} {f g h : Nat → Int}

variable {D R : Nat} {X Y : Nat → Nat → Int}

theorem Orth.test (orth : Orth D X) (lim : ∀ v, (f v).natAbs ≤ M)
    (large : 4*k*M*(D*D+2)<R) :
    ∃ N, ∀ x t, N ≤ t → 4*k*(mass (fun v => f v*vec X (R*R) v) x t).natAbs ≤ R*R*t := by
  let n := R*R
  obtain ⟨N,square⟩ := orth.energy n
  refine ⟨N,?_⟩
  intro x t ht
  have bound := dot (vec X n) f lim x t R
  have q := Int.mul_le_mul_of_nonneg_left (Int.add_le_add_right (square x t ht)
    (↑t*↑(R*R:Nat))) (Int.ofNat_nonneg M)
  have p := Int.le_trans bound q
  have first : R*(mass (fun v => f v*vec X n v) x t).natAbs ≤
      M*(t*(n*(D*D)+1)+t*n) := by
    apply Int.ofNat_le.mp
    simp only [Int.ofNat_mul,Int.ofNat_add,Int.ofNat_one] at p ⊢
    exact p
  have pos : 0 < R := by omega
  have size : n*(D*D)+1+n ≤ n*(D*D+2) := by
    have : 0 < n := Nat.mul_pos pos pos
    rw [Nat.mul_add,Nat.mul_two];omega
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm R (4*k)]
  refine Nat.le_trans (Nat.mul_le_mul_left _ first) ?_
  rw [← Nat.mul_add]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ size))) ?_
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.mul_le_mul_right (n*t) (Nat.le_of_lt large))

theorem vec.mul (n x : Nat) (X : Nat → Nat → Int) (c : Int) :
    total (fun i => (1+X i x)*c) n = ↑n*c+c*vec X n x := by
  simp only [Int.add_mul,Int.one_mul,total.add,total.const,vec]
  rw [← total.mul c]
  congr 1
  exact total.congr (fun _ _ => Int.mul_comm _ _)

theorem unbiased (one : Orth D X) (two : Orth D Y)
    (left : ∀ v, (f v).natAbs ≤ M) (right : ∀ v, (g v).natAbs ≤ M)
    (shift : ∀ i, Close (fun v => (1+X i v)*f v) (fun v => (1+Y i v)*g v)) : Close f g := by
  intro k
  let R := 4*k*M*(D*D+2)+1
  let n := R*R
  have pos : 0<n := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  obtain ⟨N,lo⟩ := one.test left (Nat.lt_succ_self (4*k*M*(D*D+2)))
  obtain ⟨P,hi⟩ := two.test right (Nat.lt_succ_self (4*k*M*(D*D+2)))
  have same := Tiny.sum (n:=n) (fun i v => (1+X i v)*f v-(1+Y i v)*g v) (fun i _ => shift i)
  have z : Tiny (fun v => (↑n:Int)*(f v-g v)+f v*vec X n v-g v*vec Y n v) := by
    apply same.eq
    intro v
    simp only [total.sub,vec.mul,Int.mul_sub]
    omega
  obtain ⟨L,eq⟩ := z (2*k)
  refine ⟨L+N+P,?_⟩
  intro x t ht
  have le := lo x t (by omega)
  have ge := hi x t (by omega)
  have totalError := Nat.mul_le_mul_left n (eq x t (by omega))
  rw [mass.sub,mass.add,mass.mul] at totalError
  let V := mass (fun v => f v-g v) x t
  let U := mass (fun v => f v*vec X n v) x t
  let W := mass (fun v => g v*vec Y n v) x t
  change 4*k*U.natAbs ≤ n*t at le
  change 4*k*W.natAbs ≤ n*t at ge
  change n*(2*k*((n:Int)*V+U-W).natAbs) ≤ n*t at totalError
  have diff : n*V.natAbs ≤ ((n:Int)*V+U-W).natAbs+U.natAbs+W.natAbs := by
    have eqn : n*V.natAbs = ((n:Int)*V).natAbs := by rw [Int.natAbs_mul,Int.natAbs_ofNat]
    omega
  have err := Nat.le_trans (Nat.le_mul_of_pos_left _ pos) totalError
  have extra := Nat.mul_le_mul_left k diff
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm k n] at extra
  rw [Nat.mul_assoc] at le ge err
  apply Nat.le_of_mul_le_mul_left _ pos
  change n*(k*V.natAbs) ≤ n*t
  omega

end Classification.General.PreNearby
