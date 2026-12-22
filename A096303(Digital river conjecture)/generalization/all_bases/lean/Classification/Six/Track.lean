import Classification.Six.Defs

namespace Classification.Six

/-- Nonnegative path with an upper inequality at coefficient c-d.
    The phase still doubles exactly, even for a translated path. -/
inductive Track (c d i x : Nat) : Nat → Nat → Prop
  | start : Track c d i x i x
  | step {j y z} (past : Track c d i x j y)
      (le : z+R.s j+d≤y+R.s y+c)
      (update : phase c d (j+1) z=2*phase c d j y%5) :
      Track c d i x (j+1) z

variable {c d i j k x y z : Nat}

theorem Track.time (p : Track c d i x j y) : i≤j := by
  induction p with
  | start => omega
  | step => omega

theorem Track.tagged {a : Nat} (p : Track c d i x j y) (tag : Tagged a c d i x) :
    Tagged a c d j y := by
  induction p with
  | start => exact tag
  | step _ _ e ih => exact ih.step e

theorem Track.same (p : Track c d i x j y) (e : j=i) : y=x := by
  cases p with
  | start => rfl
  | step t _ _ => have := t.time;omega

theorem Track.append (p : Track c d i x j y) (q : Track c d j y k z) :
    Track c d i x k z := by
  induction q with
  | start => exact p
  | step _ le e ih => exact .step ih le e

theorem Track.cutAt (p : Track c d i x j y) (lo : i≤k) (hi : k≤j) :
    ∃ v, Track c d i x k v ∧ Track c d k v j y := by
  induction p with
  | start =>
    rw [show k=i by omega];exact ⟨_,.start,.start⟩
  | @step t v w past le e ih =>
    by_cases g : k≤t
    · obtain ⟨z,q,r⟩ := ih g
      exact ⟨z,q,.step r le e⟩
    rw [show k=t+1 by omega];exact ⟨_,.step past le e,.start⟩

theorem fromPath (p : Path c i x j y) : Track c 0 i x j y := by
  induction p with
  | refl => exact .start
  | @step i x y j z e _ ih =>
    apply Track.append (j:=i+1) (y:=y) _ ih
    apply Track.step .start (by omega)
    have := residue x
    have := residue i
    unfold phase;omega

/-- Any segment starting at any clock, with the stated initial height.
    The end allowance also applies to a fresh start at the last clock. -/
def Bound (a c d N H V W : Nat) :=
  ∀ {i j x y}, j≤N → x≤H → Tagged a c d i x → Track c d i x j y →
    y≤V ∧ (j=N → y≤W)

theorem previous {n : Nat} (p : Track c d i x n y) (eq : n=j+1) (lt : i<n) :
    ∃ z, Track c d i x j z ∧ y+R.s j+d≤z+R.s z+c ∧
      phase c d (j+1) y=2*phase c d j z%5 := by
  cases p with
  | start => omega
  | step t h q =>
    cases Nat.succ.inj eq
    exact ⟨_,t,h,q⟩

theorem originPhase (Q n d c i x : Nat) :
    phase c d (Q*6^n+i) x=phase c (d+R.s Q) i x := by
  have r := Nat.mul_mod Q (6^n) 5
  rw [power n,Nat.mul_one,Nat.mod_mod] at r
  have := residue Q
  unfold phase;omega

/-- A prefix removed from the clock contributes only its digit sum.
    Here j is the local output clock. -/
theorem removeClock {Q n : Nat}
    (p : Track c d (Q*6^n+i) x (Q*6^n+j) y) (lim : j≤6^n) :
    Track c (d+R.s Q) i x j y := by
  induction j generalizing y with
  | zero =>
    have := p.time
    have t : i=0 := by omega
    subst i
    rw [p.same rfl]
    exact .start
  | succ j ih =>
    by_cases eq : i=j+1
    · subst i;rw [p.same rfl];exact .start
    rw [← Nat.add_assoc] at p
    have := p.time
    obtain ⟨v,past,le,e⟩ := previous p rfl (by omega)
    have g : R.s (Q*6^n+j)=R.s Q+R.s j := R.prefixSum Q n j lim
    rw [g] at le
    rw [Nat.add_assoc (Q*6^n) j 1,originPhase,originPhase] at e
    exact .step (ih past (by omega)) (by omega) e

def Block (a c d J L B H V W : Nat) :=
  ∀ ⦃i j x y⦄, J≤i → j≤J+L → x≤B+H → Tagged a c d i x → Track c d i x j y →
    y≤B+V ∧ (j=J+L → y≤B+W)

def Kind (a c : Nat) := (a=1 ∧ c=0) ∨ (a=2 ∧ c=1)

def smallFloor (a : Nat) := if a=1 then 110 else 60

inductive Lag : Nat → Nat → Nat → Nat → Prop
  | start {i x} (tag : Tagged 1 1 0 i x) : Lag i x i x
  | step {i x j y z} (past : Lag i x j y) (lag : y<j)
      (le : z+R.s j≤y+R.s y+1) (update : phase 1 0 (j+1) z=2*phase 1 0 j y%5) :
      Lag i x (j+1) z

end Classification.Six
