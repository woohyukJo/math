import Classification.General.RadixWalk

/-! Successive visits to the lower half of a periodic doubling orbit. The deficit from the top doubles at every intervening high phase. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t R a f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

def Low (c : Orbit b) (x : Nat) := (∃ i, c.atIndex i=x) ∧ 2*x<b-1

theorem Low.pos (low : Low c x) : 1≤x := by
  obtain ⟨⟨i,rfl⟩,_⟩ := low
  exact (c.bounds i).1

theorem Orbit.min (c : Orbit b) (i : Nat) : c.seed≤c.atIndex i := c.minimal i

theorem Orbit.low (c : Orbit b) : Low c c.seed := by
  refine ⟨⟨0,c.zero⟩,?_⟩
  have step := c.step 0
  rw [c.zero,Nat.zero_add] at step
  have := c.min 1
  have := c.small;omega

theorem Orbit.add_len (c : Orbit b) (i : Nat) :
    c.atIndex (i+c.len)=c.atIndex i := c.index_eq.mpr (Nat.add_mod_right _ _)

theorem Orbit.previous (c : Orbit b) : b-1<2*c.atIndex (c.len-1) := by
  have p := c.period.pos
  have step := c.step (c.len-1)
  rw [Nat.sub_add_cancel p,show c.atIndex c.len=c.seed by
    simpa using (c.add_len 0).trans c.zero] at step
  have := c.min (c.len-1)
  have := c.pos
  omega

structure Gap (c : Orbit b) (i d : Nat) : Prop where
  pos : 1≤d
  left : 2*c.atIndex i<b-1
  right : 2*c.atIndex (i+d)<b-1
  high : ∀ j, 1≤j → j<d → b-1<2*c.atIndex (i+j)

def Arc (c : Orbit b) (x y d : Nat) :=
  ∃ i, Gap c i d ∧ c.atIndex i=x ∧ c.atIndex (i+d)=y

theorem Low.after (low : Low c x) : ∃ y d, Arc c x y d := by
  obtain ⟨⟨i,rfl⟩,lo⟩ := low
  obtain ⟨d,⟨pos,endAt⟩,first⟩ := minimum (P:=fun d => 1≤d ∧ 2*c.atIndex (i+d)<b-1)
    ⟨c.len,c.period.pos,by rwa [c.add_len]⟩
  refine ⟨_,d,i,⟨pos,lo,endAt,?_⟩,rfl,rfl⟩
  intro j l r
  have notLow : ¬2*c.atIndex (i+j)<b-1 := fun h => Nat.not_le.mpr r (first j ⟨l,h⟩)
  have := c.step (i+j)
  omega

theorem Low.before (low : Low c y) : ∃ x d, Arc c x y d := by
  obtain ⟨⟨i,rfl⟩,lo⟩ := low
  let T := i+c.len
  have here : c.atIndex T=c.atIndex i := c.add_len _
  obtain ⟨d,⟨pos,top,start⟩,first⟩ := minimum (P:=fun d =>
      1≤d ∧ d≤T ∧ 2*c.atIndex (T-d)<b-1)
    ⟨c.len,c.period.pos,by unfold T;omega,by unfold T;simpa using lo⟩
  have eq := Nat.sub_add_cancel top
  refine ⟨_,d,T-d,⟨pos,start,by rw [eq,here];exact lo,?_⟩,rfl,by rw [eq,here]⟩
  intro j l r
  have z : ¬2*c.atIndex (T-d+j)<b-1 := by
    intro h
    have := first (d-j) ⟨by omega,by omega,by rwa [show T-(d-j)=T-d+j by omega]⟩
    omega
  have := c.step (T-d+j);omega

theorem Gap.cost (h : Gap c i d) :
    2^(d-1)*(b-1-2*c.atIndex i)+c.atIndex (i+d)=b-1 := by
  have first := c.step i
  have low := h.left
  have all (j : Nat) (fit : j+1≤d) :
      2^j*(b-1-2*c.atIndex i)+c.atIndex (i+(j+1))=b-1 := by
    induction j with
    | zero => rw [Nat.pow_zero,Nat.one_mul,Nat.zero_add];omega
    | succ j ih =>
      have prev := ih (by omega)
      have high := h.high (j+1) (by omega) fit
      have now := c.step (i+(j+1))
      rw [Nat.pow_succ',Nat.mul_assoc,
        show i+(j+1+1)=i+(j+1)+1 by omega]
      omega
  have := h.pos
  have := all (d-1) (by omega)
  rwa [Nat.sub_add_cancel h.pos] at this

theorem Arc.facts (a : Arc c x y d) :
    Low c x ∧ Low c y ∧ 1≤d ∧ 2^(d-1)*(b-1-2*x)+y=b-1 := by
  obtain ⟨i,h,rfl,rfl⟩ := a
  exact ⟨⟨⟨i,rfl⟩,h.left⟩,⟨⟨i+d,rfl⟩,h.right⟩,h.pos,h.cost⟩

theorem Arc.formula (a : Arc c x y d) :
    2^d*(b-1-2*x)=(b-1)+(b-1-2*y) := by
  obtain ⟨_,l,p,z⟩ := a.facts
  have := l.2
  rw [show d=d-1+1 by omega,Nat.pow_succ',Nat.mul_assoc];omega

end Classification.General.Radix
