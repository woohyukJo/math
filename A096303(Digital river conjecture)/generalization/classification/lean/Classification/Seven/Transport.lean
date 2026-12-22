import Classification.Seven.Terminal.Defs

namespace Classification.Seven
open Clock

variable {h a i x j y u v w : Nat}

/-- Local comparison coordinates still give the physical step at the
    last input. No digit decomposition of the output is needed. -/
theorem travel (fit : 6*h+a≤7^h) (p : Below a (7^h) i x j y) :
    R.Reaches (drift R h a) (pos R h i x) (pos R h j y) := by
  induction p with
  | refl => exact R.reachRefl _ _
  | @step i x z j y small eq _ ih =>
    have valid : Valid R h x := by
      change -((7^h:Nat):Int)≤_ ∧ _<((7^h:Nat):Int)
      omega
    have e : trial R h a i x=(z:Int) := by
      rw [trial,if_pos (by omega),Int.toNat_ofNat];omega
    refine R.reachTrans ⟨1,?_⟩ ih
    change R.T (drift R h a) _=_
    rw [Clock.step R fit valid,e]

def Across (h a u v : Nat) := Gate.Cross R (h+h) (drift R h a) u v

theorem Across.pre (p : Across h a v w) (r : R.Reaches (drift R h a) u v) :
    Across h a u w := by
  obtain ⟨t,q,lt,e⟩ := p
  exact ⟨t,R.reachTrans r q,lt,e⟩

def Aligned (h a u : Nat) :=
  (u+drift R h a)%6=2 ∨ (u+drift R h a)%6=4

theorem Aligned.step (g : Aligned h a u) : Aligned h a (R.T (drift R h a) u) := by
  have := residue u
  unfold Aligned ZeroCycle.Short.Radix.T ZeroCycle.Short.Radix.F at *
  omega

theorem Aligned.reach (g : Aligned h a u) (p : R.Reaches (drift R h a) u v) :
    Aligned h a v := by
  obtain ⟨n,rfl⟩ := p
  induction n with
  | zero => exact g
  | succ n ih =>
    rw [ZeroCycle.Short.Radix.iter_add _ n 1]
    exact ih.step

theorem Across.aligned (p : Across h (a+1) u v) (fit : 6*h+(a+1)≤7^h)
    (g : Aligned h (a+1) u) : Aligned h a v := by
  obtain ⟨t,q,_,step⟩ := p
  have tag := (g.reach q).step
  rw [step] at tag
  have := power (h+h)
  unfold Aligned drift at *
  change (7^(h+h)+v+(7^h-6*h-(a+1)))%6=2 ∨
    (7^(h+h)+v+(7^h-6*h-(a+1)))%6=4 at tag
  change (v+(7^h-6*h-a))%6=2 ∨ (v+(7^h-6*h-a))%6=4
  omega

end Classification.Seven
