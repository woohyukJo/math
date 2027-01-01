import Classification.General.PreInnerLag

/-!
Strict passage in FastBand §4. A run of nonzero stable phases sees
a binary 10 in every two short intervals. The common length b/11 of
the intervals is convenient and avoids logarithms.
-/
namespace Classification.General.PreInner

variable {b t s j r : Nat} {p : Int}

def tag (b : Nat) (p : Int) (t : Nat) : Int := ((2 : Int)^t*p) % ↑(b-1 : Nat)

def Good (b : Nat) (d : Int) : Prop := ↑(b-1 : Nat) ≤ 2*d ∧ 4*d < 3*↑(b-1 : Nat)

theorem tag_bounds (hb : 2 ≤ b) (st : Projection.StableNonzero b p) (t : Nat) :
    0 < tag b p t ∧ tag b p t < ↑(b-1 : Nat) := by
  have nz := st.ne t
  have lo := Int.emod_nonneg ((2 : Int)^t*p) (by omega : (↑(b-1 : Nat) : Int) ≠ 0)
  exact ⟨by unfold tag; omega,Int.emod_lt_of_pos _ (by omega)⟩

theorem tag_step (hb : 2 ≤ b) (st : Projection.StableNonzero b p) (t : Nat) :
    tag b p (t+1) = if 2*tag b p t < ↑(b-1 : Nat) then 2*tag b p t
      else 2*tag b p t-↑(b-1 : Nat) := by
  have step : tag b p (t+1) = (2*tag b p t) % ↑(b-1 : Nat) := by
    rw [tag,tag,Int.pow_succ,Int.mul_comm _ 2,Int.mul_assoc,Int.mul_emod 2 ((2 : Int)^t*p),
      Int.mul_emod 2 (((2 : Int)^t*p)%↑(b-1 : Nat)),Int.emod_emod]
  obtain ⟨lo,hi⟩ := tag_bounds hb st t
  rw [step]
  split
  · exact Int.emod_eq_of_lt (by omega) (by omega)
  have e : 2*tag b p t % ↑(b-1 : Nat) = (2*tag b p t-↑(b-1 : Nat)) % ↑(b-1 : Nat) := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    rw [show 2*tag b p t-(2*tag b p t-↑(b-1 : Nat)) = ↑(b-1 : Nat) by omega,
      Int.emod_self]
  exact e.trans (Int.emod_eq_of_lt (by omega) (by omega))

theorem reaches_high (hb : 2 ≤ b) (st : Projection.StableNonzero b p)
    (size : b-1 ≤ 2^r) (s : Nat) :
    ∃ t, s ≤ t ∧ t < s+r ∧ ↑(b-1 : Nat) ≤ 2*tag b p t := by
  apply Classical.byContradiction
  intro none
  have grow (j : Nat) (hj : j ≤ r) : ↑(2^j : Nat) ≤ tag b p (s+j) := by
    induction j with
    | zero =>
      rw [Nat.pow_zero,Nat.add_zero]
      have := (tag_bounds hb st s).1
      omega
    | succ j ih =>
      have prev := ih (by omega)
      have low : 2*tag b p (s+j) < ↑(b-1 : Nat) :=
        Int.lt_of_not_ge fun h => none ⟨s+j,by omega,by omega,h⟩
      rw [show s+j.succ=s+j+1 by omega,tag_step hb st,if_pos low,
        Nat.pow_succ',Int.ofNat_mul,Int.ofNat_two]
      omega
  have := grow r (Nat.le_refl _)
  have := (tag_bounds hb st (s+r)).2
  omega

theorem reaches_good (hb : 2 ≤ b) (st : Projection.StableNonzero b p)
    (size : b-1 ≤ 2^r) (high : ↑(b-1 : Nat) ≤ 2*tag b p s) :
    ∃ t, s ≤ t ∧ t < s+r ∧ Good b (tag b p t) := by
  apply Classical.byContradiction
  intro none
  have grow (j : Nat) (hj : j ≤ r) :
      ↑(b-1 : Nat) ≤ 2*tag b p (s+j) ∧ ↑(2^j : Nat) ≤ (↑(b-1 : Nat) : Int)-tag b p (s+j) := by
    induction j with
    | zero =>
      rw [Nat.pow_zero,Nat.add_zero]
      have := (tag_bounds hb st s).2
      omega
    | succ j ih =>
      obtain ⟨prev,cost⟩ := ih (by omega)
      have large : 3*↑(b-1 : Nat) ≤ 4*tag b p (s+j) :=
        Int.le_of_not_gt fun h => none ⟨s+j,by omega,by omega,prev,h⟩
      rw [show s+j.succ=s+j+1 by omega,tag_step hb st,if_neg (by omega),
        Nat.pow_succ',Int.ofNat_mul,Int.ofNat_two]
      omega
  have := (grow r (Nat.le_refl _)).2
  have := (tag_bounds hb st (s+r)).1
  omega

theorem good_block (hb : 128 ≤ b) (st : Projection.StableNonzero b p) (s : Nat) :
    ∃ t, s ≤ t ∧ t < s+2*(b/11) ∧ Good b (tag b p t) := by
  have hb' : 2 ≤ b := by omega
  have big := Reverse.power_affine (by decide : 2 ≤ 2) (a := 11) (c := 11) (k := 11)
    (by decide) (by decide) (by omega : 11 ≤ b/11)
  have size : b-1 ≤ 2^(b/11) := by omega
  obtain ⟨u,hu,hu',hi⟩ := reaches_high hb' st size s
  obtain ⟨t,ht,ht',ok⟩ := reaches_good hb' st size hi
  exact ⟨t,by omega,by omega,ok⟩

end Classification.General.PreInner
