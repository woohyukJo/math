import Classification.General.PreLawUniform

/-! Pass from the product law to a sparse exceptional set for a fixed signed distance. -/
namespace Classification.General.PreNearby

variable {b m n e B k s U H i j N M : Nat} {A : Int} {f g h : Nat → Int}

open HeightRows
def Rare (b k : Nat) (P : Nat → Prop) := ∃ L, SparseAt b k L P

variable {P Q : Nat → Prop}

theorem Rare.weaken (h : Rare b k P) (le : j ≤ k) (sub : ∀ x, Q x → P x) :
    Rare b j Q := by
  obtain ⟨L,src⟩ := h
  refine ⟨L,?_⟩
  intro x t p room size
  obtain ⟨xs,small,mem⟩ := src x t p room size
  exact ⟨xs,Nat.le_trans (Nat.mul_le_mul_right _ le) small,
    fun v l u bad => mem v l u (sub v bad)⟩

theorem Rare.add (a : Rare b (2*k) P) (c : Rare b (2*k) Q) :
    Rare b k (fun v => P v ∨ Q v) := by
  obtain ⟨m,X⟩ := a
  obtain ⟨n,Y⟩ := c
  refine ⟨m+n,?_⟩
  intro x t p size long
  rw [Nat.add_mul] at long
  obtain ⟨xs,lx,cx⟩ := X x t p size (by omega)
  obtain ⟨ys,ly,cy⟩ := Y x t p size (by omega)
  rw [Nat.mul_assoc] at lx ly
  exact ⟨xs++ys,by rw [List.length_append,Nat.mul_add];omega,
    fun v l u bad => List.mem_append.mpr (bad.imp (cx v l u) (cy v l u))⟩

theorem rare_many {F : Nat → Nat → Prop}
    (each : ∀ i < n, Rare b (2^n*k) (F i)) :
    Rare b k (fun v => ∃ i < n, F i v) := by
  induction n generalizing k with
  | zero => exact ⟨0,fun _ _ _ _ _ => ⟨[],by simp,by simp⟩⟩
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at each
    have prev := ih (k:=2*k) (fun _ hi => each _ (by omega))
    have last := (each n (Nat.lt_succ_self n)).weaken
      (Nat.le_mul_of_pos_left (2*k) (Nat.pow_pos (by decide))) (fun _ h => h)
    apply (prev.add last).weaken (Nat.le_refl _)
    rintro v ⟨i,hi,yes⟩
    by_cases eq : i=n
    · subst i;exact Or.inr yes
    exact Or.inl ⟨_,by omega,yes⟩

theorem support (bin : ∀ v, f v=0 ∨ f v=1) (x t : Nat) :
    ∃ xs : List Nat, (xs.length:Int)=mass f x t ∧
      ∀ v, x ≤ v → v < x+t → f v ≠ 0 → v ∈ xs := by
  induction t with
  | zero => exact ⟨[],by simp [mass,total],by intros;omega⟩
  | succ t ih =>
    obtain ⟨xs,size,mem⟩ := ih
    have eq : mass f x (t+1)=mass f x t+f (x+t) := rfl
    rcases bin (x+t) with no|yes
    · refine ⟨xs,by rw [eq,no,Int.add_zero,size],?_⟩
      intro v l h bad
      have ne : v ≠ x+t := fun e => bad (e.symm ▸ no)
      exact mem v l (by omega) bad
    refine ⟨(x+t)::xs,by rw [eq,yes,List.length_cons,Int.ofNat_add,size];rfl,?_⟩
    intro v l h bad
    by_cases same : v=x+t
    · exact List.mem_cons.mpr (.inl same)
    exact List.mem_cons.mpr (.inr (mem v l (by omega) bad))

theorem count_limit {P C t : Nat} {v : Int} (pos : 0 < P)
    (mean : (↑(2*k:Nat):Int)*v ≤ P)
    (err : (2*k)*(↑P*(C:Int)-(t:Int)*v).natAbs ≤ t) : k*C ≤ t := by
  have high := Int.mul_le_mul_of_nonneg_left mean (Int.ofNat_nonneg t)
  have aux : (↑(2*k:Nat):Int)*(↑P*(C:Int)-(t:Int)*v) ≤ t :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left Int.le_natAbs (Int.ofNat_nonneg _))
      (by rw [← Int.ofNat_mul];exact Int.ofNat_le.mpr err)
  have top := Nat.le_mul_of_pos_left t pos
  rw [Int.mul_sub,Int.mul_left_comm _ (↑P:Int),Int.mul_left_comm _ (t:Int)] at aux
  rw [← Int.ofNat_mul,← Int.ofNat_mul,Nat.mul_assoc 2, Nat.mul_left_comm P 2] at aux
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_comm P t] at top ⊢
  omega

theorem rare_failure (hb : 2 ≤ b) (A : Int) (s e L : Nat)
    (deep : Deep b L e) (z : Int) (dvd : b-1 ∣ z.natAbs)
    (large : 2*k*(z.natAbs+6) ≤ L) :
    Rare b k (fun v => failed b (b^e) z (sample b (b^e) A (b^e*L) s v) ≠ 0) := by
  let B := b^e
  let H := B*L
  let P := B^H
  let F := failed b B z
  let c := cube B H F
  have pos : 0 < P := Nat.pow_pos (Nat.pow_pos (by omega : 0 < b))
  have mean : (↑(2*k:Nat):Int)*c ≤ P := by
    have banked : (L:Int)*c ≤ (P:Int)*energy z :=
      absorption hb (Nat.pow_pos (by omega)) (bank hb deep) dvd
    have high : energy z ≤ ↑(z.natAbs+6:Nat) := by unfold energy;split <;>omega
    have nneg : 0 ≤ c := by
      have := cube.mono (B:=B) (n:=H) (f:=fun _ => 0) (g:=F)
        (fun xs => by change 0 ≤ failed b B z xs;rcases failed.range b B z xs with h|h <;> omega)
      simpa only [cube.const,Int.mul_zero] using this
    have less := Int.le_trans (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr large) nneg)
      (Int.le_trans banked (Int.mul_le_mul_of_nonneg_left high (Int.ofNat_nonneg P)))
    apply Int.le_of_mul_le_mul_right _ (by omega : 0 < (↑(z.natAbs+6:Nat):Int))
    rw [Int.mul_right_comm,← Int.ofNat_mul]; exact less
  let E := fun xs => (P:Int)*F xs-c
  have zero : cube B H E=0 := by
    unfold E
    rw [cube.sub,cube.mul,cube.const]
    exact Int.sub_self _
  have bound (xs : List Nat) : (E xs).natAbs ≤ P+c.natAbs := by
    unfold E F
    rcases failed.range b B z xs with l|l <;> rw [l] <;> simp only [Int.mul_zero,Int.mul_one] <;> omega
  obtain ⟨N,ok⟩ := flat hb A s H e E _ bound zero (2*k)
  refine ⟨N,?_⟩
  intro x t p _ size
  have := Nat.le_mul_of_pos_right N (by omega : 0 < p+1)
  have err := ok x t (by omega)
  let f := fun v => F (sample b B A H s v)
  obtain ⟨xs,eq,mem⟩ := support (f:=f) (fun _ => failed.range _ _ _ _) x t
  refine ⟨xs,?_,mem⟩
  apply count_limit pos mean
  rw [eq]
  change 2*k*(mass (fun v => (P:Int)*f v-c) x t).natAbs ≤ t at err
  rwa [mass.sub,mass.mul,mass.const] at err

end Classification.General.PreNearby
