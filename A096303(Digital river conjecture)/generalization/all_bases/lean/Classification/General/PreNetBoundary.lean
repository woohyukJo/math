import Classification.General.PreNetModel

/-! Only a small proportion of a complete block is close to an indicated boundary. -/
namespace Classification.General.PreNearby.Spread

variable {b B n m e D i j k H L M N R x y w u t l : Nat} {f g : Nat → Int}
  {X Y : Nat → Nat → Int}

theorem count_cast (P : Nat → Prop) (n : Nat) :
    (count P n : Int) = total (fun i => ↑(bit (P i))) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count,total,Int.ofNat_add,ih]

theorem front (M n : Nat) : count (fun v => v<M) n = min M n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count,ih]
    unfold bit
    split <;> omega

theorem back (M n : Nat) : count (fun v => M≤v) n = n-M := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count,ih]
    unfold bit
    split <;> omega

def danger (P B x : Nat) := x%P < 2*B ∨ P ≤ x%P+2*B

theorem band (D M : Nat) (pos : 0 < D) (x : Nat) :
    count (fun i => danger D M (x+i)) D ≤ 4*M := by
  let F := fun i => i<2*M ∨ D-2*M ≤ i
  have bound : count F D ≤ 4*M := by
    have := count_union (fun i => i<2*M) (fun i => D-2*M ≤ i) D
    rw [front,back] at this
    unfold F;omega
  have eq : (count (fun i => danger D M (x+i)) D:Int)=↑(count F D) := by
    rw [count_cast,count_cast]
    refine Eq.trans (total.congr ?_) (total.cyclic (fun v => ↑(bit (F v)))
      (Nat.le_of_lt (Nat.mod_lt x pos)))
    intro i _
    dsimp only [danger,F]
    rw [Nat.add_mod_mod,Nat.add_comm x]
    congr 2
    exact propext (by omega)
  omega

theorem block_bound {K : Nat} (P : Nat → Prop) (each : ∀ j<n,
    count (fun i => P (j*m+i)) m ≤ K) : count P (n*m) ≤ n*K := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [Nat.succ_mul,join,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun _ l => each _ (by omega))) (each _ (Nat.le_refl _))

theorem count_guard (p : 0<D) (split : D ∣ B) (y M : Nat) :
    count (fun v => danger D M (y+v)) B ≤ B/D*(4*M) := by
  have test := block_bound (n:=B/D) (m:=D) (K:=4*M)
    (fun v => danger D M (y+v)) (fun j _ => by
      simp only [← Nat.add_assoc]
      exact band D M p _)
  rwa [Nat.div_mul_cancel split] at test

theorem count_many (F : Nat → Nat → Prop)
    (each : ∀ i<n, count (F i) B ≤ M) : count (fun v => ∃ i<n, F i v) B ≤ n*M := by
  induction n with
  | zero => simp only [Nat.not_lt_zero,false_and,exists_false,Nat.zero_mul]
            exact of_list (xs:=[]) (by simp)
  | succ n ih =>
    have a := ih (fun i h => each i (by omega))
    have g := each n (Nat.le_refl _)
    rw [Nat.succ_mul]
    apply Nat.le_trans _ (Nat.add_le_add a g)
    apply Nat.le_trans _ (count_union _ _ _)
    apply mono
    rintro v _ ⟨j,h,ok⟩
    by_cases eq : j=n
    · subst j; exact .inr ok
    exact .inl ⟨j,by omega,ok⟩

theorem no_carry (_p : 0<D) (ok : ¬danger D M x)
    (low : x ≤ y+2*M) (high : y ≤ x+2*M) : y/D=x/D := by
  have eq := Nat.div_add_mod x D
  unfold danger at ok
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm];omega
  rw [Nat.succ_mul,Nat.mul_comm]
  omega

end Classification.General.PreNearby.Spread
