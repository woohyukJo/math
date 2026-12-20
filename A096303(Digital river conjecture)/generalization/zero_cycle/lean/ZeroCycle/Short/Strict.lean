import ZeroCycle.Short.CapLate
import ZeroCycle.Short.Boost
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

structure Lag (k : Nat) (y : Nat → Int) : Prop where
  below : ∀ i≤b^k, y i<i
  inside : ∀ i<b^k, 0≤y i → y (i+1)+R.s i=(R.F (y i).toNat:Int)+1
  enter : ∀ i<b^k, y i<0 → y (i+1)+R.s i≤((D*k:Nat):Int)-1
  aligned : ∀ i≤b^k, 0≤y i → R.EqD (y i) i

theorem lagUpper {k : Nat} {y : Nat → Int} (h : R.Lag k y) (i : Nat) (hi : i<b^k) :
    y (i+1)+R.s i ≤ max (((D*k:Nat):Int)-1) ((R.F (y i).toNat:Int)+1) := by
  by_cases p : 0≤y i
  · have := h.inside i hi p;omega
  have := h.enter i hi (by omega);omega

theorem digitUnder {k d x : Nat} (hd : d ≤ b) (hx : x < d*b^k) :
    R.s x ≤ D*k+d-1 := by
  have a := R.splitDigit x k
  have q : x/b^k < d := (Nat.div_lt_iff_lt_mul (R.pow_pos _)).mpr hx
  have c := R.lowDigits k (x%b^k) (Nat.mod_lt _ (R.pow_pos _))
  rw [R.small (x/b^k) (by omega)] at a
  omega

theorem lagBase {k : Nat} {y : Nat → Int} (l : 5≤k) (u : k≤28) (h : R.Lag k y) : y (b^k) ≤ 2*R.B := by
  let v := fun i => (y i).toNat
  have hH : D*k≤R.H := by unfold H;have := Nat.mul_le_mul_left D u;omega
  have e := R.pow_mono (by omega : 4≤k)
  have aux (i : Nat) (hi : i ≤ b^4) (pos : 0≤y i) :
      ∃ l≤i, v l≤R.H ∧ R.Diagonal l i v ∧ R.InPhase l i v ∧ ∀ j, l≤j → j≤i → v j<j := by
    have base (j : Nat) (hj : j≤b^4) (hn : 0≤y j) :
        R.EqD (v j) j ∧ v j<j := by
      have t := h.aligned j (by omega) hn
      have u := h.below j (by omega)
      unfold v
      rw [show ((y j).toNat:Int)=y j by omega]
      exact ⟨t,by omega⟩
    induction i with
    | zero => have := h.below 0 (by omega);omega
    | succ i ih =>
      obtain ⟨p,l⟩ := base _ hi pos
      by_cases neg : y i<0
      · have w := h.enter i (by omega) neg
        refine ⟨i+1,by omega,by unfold v;omega,fun j a b' => by omega,?_,?_⟩
        · intro j a c;rw [show j=i+1 by omega];exact p
        intro j a c;rw [show j=i+1 by omega];exact l
      obtain ⟨j,u,a,g,s,d⟩ := ih (by omega) (by omega)
      refine ⟨j,by omega,a,?_,?_,?_⟩
      · intro t ht ht'
        by_cases z : t=i
        · subst t
          have w := h.inside i (by omega) (by omega)
          unfold v;omega
        exact g _ ht (by omega)
      · intro t ht ht'
        by_cases z : t=i+1
        · subst t;exact p
        exact s _ ht (by omega)
      intro t ht ht'
      by_cases z : t=i+1
      · subst t;exact l
      exact d _ ht (by omega)
  obtain ⟨f,hf⟩ := R.Hlate
  have run (i : Nat) (hi : b^4≤i) (hu : i≤b^k) : f i (v i) := by
    induction hi with
    | refl =>
      apply (hf _ (by omega)).1
      by_cases pos : 0≤y (b^4)
      · obtain ⟨i,l,a,g,s,d⟩ := aux _ (by omega) pos
        exact (R.lagWord g s a (Or.inl d) l (by omega)).2 rfl
      unfold v;omega
    | @step i hi ih =>
      change b^4≤i at hi
      change f (i+1) (v (i+1))
      by_cases neg : y i<0
      · have := h.enter i hu neg
        apply (hf _ (by omega)).1
        unfold v;omega
      by_cases ex : y (i+1)<0
      · apply (hf _ (by omega)).1;unfold v;omega
      apply (hf i hi).2.2 _ (ih (by omega))
      · intro _
        have p := h.aligned i (by omega) (by omega)
        unfold v
        rw [show ((y i).toNat:Int)=y i by omega,show (i:Int)+↑(0:Nat)+1-↑(1:Nat)=i by omega]
        exact p
      have := h.inside i hu (by omega)
      unfold v
      omega
  have t := (hf _ e).2.1 _ (run _ e (by omega))
  unfold v at t
  omega

end ZeroCycle.Short.Radix
