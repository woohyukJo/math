import Classification.General.BarrierSpeed
import Classification.General.Projection
import Classification.General.OuterTransfer

/-!
Launch after a carry. A negative input of size at most 1+5Dk/4
can be repaired in two steps. One early negative output is harmless:
the following input is large enough for the second exit clause.
-/

namespace Classification.General.Launch

variable {b I M p k t : Nat} {C A : Int} {allow : Int → Prop} {x : Nat → Int}

def Admissible (b : Nat) (A : Int) (allow : Int → Prop) (t : Nat) (y : Int) :=
  ∃ label, allow label ∧ Chart.Normal b A ⟨t,y⟩ label

/-- The two early conditions, phrased by assuming the upper target is
missed. The only alternative is a short negative output from a small
initial input before clock two. -/
def EarlyAt (b I M : Nat) (C : Int) (allow : Int → Prop) (p : Nat) : Prop :=
  ∀ (t : Nat) (x : Nat → Int), t ≤ I → 0 ≤ x t → (t ≤ 1 ∨ (M : Int) ≤ x t) →
    Admissible b C allow t (x t) →
    (∀ i, t ≤ i → i ≤ b^p → x i < ↑(b^p : Nat)) →
    (∀ i, t ≤ i → i < b^p → 0 ≤ x i → x (i+1) = Chart.positive b C i (x i).toNat) →
      (x t < M ∧ ∃ j, t ≤ j ∧ j+1 < I ∧ 0 ≤ x j ∧ x (j+1) < 0)

def Early (b : Nat) (C : Int) (allow : Int → Prop) : Prop :=
  ∃ I M N : Nat, 2 ≤ I ∧ ∀ p ≥ N, EarlyAt b I M C allow p

/-- A local deficit is measured from the previous integer. -/
def Ready (b k : Nat) (x : Int) := -1-↑(5*((b-1)*k)/4 : Nat) ≤ x

def Restore (b k I : Nat) (C : Int) (x : Nat → Int) : Prop :=
  ∀ j < I, Ready b k (x j) → x j < 0 →
    x j + ↑((b-1)*k : Nat) + C - ↑(digits b (-1-x j).toNat) - ↑I - 2 ≤ x (j+1)

structure Warm (b k I M : Nat) (C : Int) : Prop where
  large : 4*(C.natAbs+I+M+4) ≤ (b-1)*k
  cheap : ∀ v, v ≤ 5*((b-1)*k)/4 → 8*digits b v ≤ (b-1)*k
  room : 1 + 5*((b-1)*k)/4 < b^k

theorem eventual_warm (hb : 2 ≤ b) (C : Int) (I M : Nat) :
    ∃ N, ∀ k ≥ N, Warm b k I M C := by
  obtain ⟨n,fit⟩ := affine_pow hb (10*(b-1)) (10*(b-1)+2)
  refine ⟨8*n+4*(C.natAbs+I+M+4),?_⟩
  intro k hk
  have plenty := Nat.le_mul_of_pos_left k (by omega : 0 < b-1)
  have bound := fit (k/8) (by omega)
  have paid := Nat.mul_le_mul_left (b-1) (by omega : k ≤ 8*(k/8)+8)
  rw [Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm (b-1) 8] at paid
  rw [Nat.mul_assoc] at bound
  have space : 1 + 5*((b-1)*k)/4 < b^(k/8) := by omega
  refine ⟨by omega,?_,Nat.lt_of_lt_of_le space (Nat.pow_le_pow_right (by omega) (by omega))⟩
  intro v hv
  have cost := digits_power_bound hb (Nat.lt_of_le_of_lt hv (by omega : 5*((b-1)*k)/4 < b^(k/8)))
  have := Nat.mul_le_mul_left (b-1) (by omega : 8*(k/8) ≤ k)
  rw [Nat.mul_left_comm] at this
  omega

theorem Warm.gain (warm : Warm b k I M C) (fix : Restore b k I C x)
    {j : Nat} (hj : j < I) (ready : Ready b k (x j)) (neg : x j < 0) :
    8*x j + 7*↑((b-1)*k : Nat) - 8*(↑C.natAbs+↑I+2) ≤ 8*x (j+1) := by
  have := fix j hj ready neg
  unfold Ready at ready
  have := warm.cheap (-1-x j).toNat (by omega)
  have cost : -C ≤ (C.natAbs : Int) := by simpa using Int.le_natAbs (a := -C)
  omega

theorem Warm.repair (warm : Warm b k I M C) (fix : Restore b k I C x)
    (enough : 2 ≤ I) (init : Ready b k (x 0)) :
    ∃ i ≤ 2, 0 ≤ x i ∧ (i ≤ 1 ∨ (M : Int) ≤ x i) := by
  by_cases first : 0 ≤ x 0
  · exact ⟨0,by decide,first,.inl (by decide)⟩
  by_cases second : 0 ≤ x 1
  · exact ⟨1,by decide,second,.inl (by decide)⟩
  have large := warm.large
  have a := warm.gain fix (by omega : 0 < I) init (by omega)
  rw [show (0:Nat)+1=1 by rfl] at a
  have near : Ready b k (x 1) := by unfold Ready at *; omega
  have b' := warm.gain fix (by omega : 1 < I) near (by omega)
  rw [show (1:Nat)+1=2 by rfl] at b'
  unfold Ready at init
  exact ⟨2,by decide,by omega,.inr (by omega)⟩

/-- A short local sign loss is followed by a large positive input.
This is the only place the bound I on the initial clocks is used. -/
theorem Warm.retry (hb : 2 ≤ b) (warm : Warm b k I M C) (fix : Restore b k I C x)
    {j : Nat} (hj : j+1 < I)
    (step : x (j+1) = Chart.positive b C j (x j).toNat) (neg : x (j+1) < 0) :
    (M : Int) ≤ x (j+1+1) := by
  have down : -C ≤ (C.natAbs : Int) := by simpa using Int.le_natAbs (a:=-C)
  have large := warm.large
  have cheap := digits_le_value hb j
  unfold Chart.positive at step
  have ready : Ready b k (x (j+1)) := by unfold Ready; omega
  have gain := warm.gain fix hj ready neg
  omega

theorem Warm.ordinary (hb : 2 ≤ b) (warm : Warm b k I M C)
    (fix : Restore b k I C x) (early : EarlyAt b I M C allow p)
    (hi : I ≤ b^p) (ht : t ≤ I) (init : 0 ≤ x t) (good : t ≤ 1 ∨ (M : Int) ≤ x t)
    (tag : ∀ j, t ≤ j → j ≤ I → Admissible b C allow j (x j))
    (steps : ∀ j, t ≤ j → j < b^p → 0 ≤ x j → x j < ↑(b^p : Nat) →
      x (j+1) = Chart.positive b C j (x j).toNat) :
    ∃ j, t ≤ j ∧ j ≤ b^p ∧ ↑(b^p : Nat) ≤ x j := by
  apply Classical.byContradiction
  intro none
  have upper : ∀ i, t ≤ i → i ≤ b^p → x i < ↑(b^p : Nat) :=
    fun i l u => Int.lt_of_not_ge (fun bad => none ⟨i,l,u,bad⟩)
  have use (i : Nat) (first : t ≤ i) (last : i ≤ I)
      (pos : 0 ≤ x i) (ok : i ≤ 1 ∨ (M : Int) ≤ x i) :=
    early i x last pos ok (tag i first last)
      (fun j a => upper j (by omega))
      (fun j a b h => steps j (by omega) b h (upper j (by omega) (Nat.le_of_lt b)))
  obtain ⟨_,j,lo,ion,pos,neg⟩ := use _ (Nat.le_refl _) ht init good
  have up := warm.retry hb fix ion
    (steps j lo (by omega) pos (upper j lo (by omega))) neg
  have := (use _ (by omega) (by omega) (by omega) (.inr up)).1
  omega

/-- An unboosted cell with a signed initial deficit reaches its top
within the width of the cell. -/
theorem Warm.launch (hb : 2 ≤ b) (warm : Warm b k I M C)
    (fix : Restore b k I C x) (early : EarlyAt b I M C allow p)
    (hi : I ≤ b^p) (enough : 2 ≤ I) (init : Ready b k (x 0))
    (tag : ∀ j, j ≤ I → Admissible b C allow j (x j))
    (steps : ∀ j, j < b^p → 0 ≤ x j → x j < ↑(b^p : Nat) →
      x (j+1) = Chart.positive b C j (x j).toNat) :
    ∃ j ≤ b^p, ↑(b^p : Nat) ≤ x j := by
  obtain ⟨i,small,pos,good⟩ := warm.repair fix enough init
  obtain ⟨j,_,last,hit⟩ := warm.ordinary hb fix early hi (by omega) pos good
    (fun l _ h => tag l h) (fun l _ h => steps l h)
  exact ⟨j,last,hit⟩

/-- The same repair works with arbitrary additional gains when the
ordinary coefficient is at least the barrier margin. -/
theorem Warm.fast {d : Nat} (hb : 11 ≤ b) (hd : 1 ≤ d) (hd' : d < b) (warm : Warm b k I M C)
    (fix : Restore b k I C x) (hp : 6 ≤ p)
    (enough : 2 ≤ I) (init : Ready b k (x 0))
    (steps : ∀ j, j ≤ d*b^(p-1) → 0 ≤ x j → x j < ↑(d*b^p : Nat) →
      x j+digits b (x j).toNat+↑(Reverse.margin b)-digits b j ≤ x (j+1)) :
    ∃ j ≤ d*b^(p-1)+1, ↑(d*b^p : Nat) ≤ x j := by
  obtain ⟨i,small,pos,_⟩ := warm.repair fix enough init
  have speed := Barrier.speed hb (Nat.le_refl _) hd hd' hp small pos
  obtain ⟨j,_,last,hit,_⟩ := speed (fun t _ => steps t)
  exact ⟨j,last,hit⟩

end Classification.General.Launch
