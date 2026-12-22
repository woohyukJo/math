import Classification.OctalUpperTasks

namespace Classification.Octal.Envelope

def phase (c d i x : Nat) := (i+1+d+6*(x+c))%7
def Tagged (a c d i x : Nat) := octLabel (phase c d i x)=(if a=1 then 3 else 1)

/-- Nonnegative path with an upper inequality at coefficient c-d.
    The phase still doubles exactly, even for a translated path. -/
inductive Track (c d i x : Nat) : Nat → Nat → Prop
  | start : Track c d i x i x
  | step {j y z} (past : Track c d i x j y)
      (le : z+O.s j+d≤y+O.s y+c)
      (update : phase c d (j+1) z=2*phase c d j y%7) :
      Track c d i x (j+1) z

variable {a c d i j k x y z : Nat}

theorem Track.time (p : Track c d i x j y) : i≤j := by
  induction p with
  | start => omega
  | step => omega

theorem Track.tagged (p : Track c d i x j y) (tag : Tagged a c d i x) :
    Tagged a c d j y := by
  induction p with
  | start => exact tag
  | @step k v w _ _ e ih =>
    unfold Tagged at *
    rw [e]
    exact (table8.stable ⟨_,Nat.mod_lt _ (by decide : 0<7)⟩).trans ih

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

theorem fromPath (p : Ascend.Path c i x j y) : Track c 0 i x j y := by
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

end Classification.Octal.Envelope
