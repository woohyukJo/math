import Classification.General.RadixRunStarts

/-! Price bounds on a nonrepeating segment of the phase cycle. All estimates on this segment use only the last-input alternative and the one-step price decrease. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

namespace Run
variable {P : Nat → Prop}

structure Strip (c : Orbit b) (G : Nat → Nat) (S E : Nat) : Prop where
  floor : ∀ i, S≤i → i<E → 6≤G i
  top : ∀ i, S≤i → i<E → 2*G i≤b+2
  step : ∀ i, S≤i → i+1<E → G i≤G (i+1)+1
  choice : ∀ i, S≤i → i<E → c.atIndex i≤G i ∨ b-1+G i≤2*c.atIndex i+1

structure Context (c : Orbit b) (G : Nat → Nat) (S E R : Nat) : Prop where
  base : 257≤b
  radix : b-1≤2^R
  big : 60*(R*R)<b-1
  span : E≤S+c.len
  strip : Strip c G S E

structure Step (c : Orbit b) (S E i d : Nat) : Prop where
  left : S≤i
  endAt : i+d<E
  gap : Gap c i d
  long : 2≤d
  big : 3<c.atIndex (i+d)

namespace Strip
variable (a : Strip c G S E)
include a

theorem bound (left : S≤i) (right : i+j<E) : G i≤G (i+j)+j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show i+j.succ=i+j+1 by omega] at right ⊢
    have := ih (by omega)
    have := a.step (i+j) (by omega) right;omega

theorem end_price (left : S≤i) (right : i<E) (high : b-1<2*c.atIndex i)
    (big : 3<c.atIndex (i+1)) : G i≤c.atIndex (i+1)+1 := by
  have := a.choice i left right
  have := a.top i left right
  have := c.step i
  omega

theorem start_price (left : S≤i) (right : i<E)
    (side : 2*c.atIndex i<b-1 ∨ c.atIndex (i+1)≤3) : c.atIndex i≤G i := by
  have := a.choice i left right
  have := a.floor i left right
  have := c.step i
  omega

theorem slope (a' : Step c S E i d) : c.atIndex i≤c.atIndex (i+d)+d := by
  have := a'.left
  have := a'.long
  have := a'.endAt
  have left := a.start_price a'.left (by omega) (.inl a'.gap.left)
  have drift := a.bound a'.left (by omega : i+(d-1)<E)
  have last := a'.gap.high (d-1) (by omega) (by omega)
  have large := a'.big
  have eq : i+(d-1)+1=i+d := by omega
  have := a.end_price (by omega : S≤i+(d-1)) (by omega) last (by rwa [eq])
  rw [eq] at this;omega
end Strip

namespace Context
variable (a : Context c G S E R)
include a

theorem wide : 8≤R ∧ 16*R<b-1 := by
  have high := tiny a.base a.radix
  have := Nat.mul_le_mul_right R high
  have := a.big;omega

theorem distinct (left : S≤i) (ord : i<j) (right : j<E) : c.atIndex i ≠ c.atIndex j := by
  intro eq
  have := Nat.le_of_dvd (by omega : 0<j-i) (c.returns (Nat.le_of_lt ord) eq)
  have := a.span;omega

theorem length (g : Gap c i d) : d≤R := by
  have := g.pos
  have := g.left
  have := c.bounds (i+d)
  have := g.cost
  have := a.radix
  have := Nat.le_mul_of_pos_right (2^(d-1)) (by omega : 0<b-1-2*c.atIndex i)
  apply Nat.le_of_not_gt;intro l
  have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : R≤d-1)
  omega

theorem last (f : Step c S E i d) : Last c (i+d) := by
  have eq := (show Arc c (c.atIndex i) (c.atIndex (i+d)) d from ⟨i,f.gap,rfl,rfl⟩).formula
  have := a.length f.gap
  have := a.wide
  have := a.strip.slope f
  have := f.gap.left
  have := f.gap.right
  have bound := Nat.mul_le_mul_right (b-1-2*c.atIndex i)
    (Nat.pow_le_pow_right (by decide : 0<2) f.long)
  rw [show 2^2=4 by rfl] at bound
  exact ⟨f.gap.right,by omega⟩

theorem move (f : Step c S E i d) :
    2^d*defect b (c.atIndex i)=(b-1)+defect b (c.atIndex (i+d)) ∧
    defect b (c.atIndex (i+d))≤defect b (c.atIndex i)+2*d ∧
    defect b (c.atIndex i)≠defect b (c.atIndex (i+d)) := by
  have := f.gap.left
  have := f.gap.right
  have := a.strip.slope f
  have := f.long
  have := a.distinct f.left (by omega : i<i+d) f.endAt
  exact ⟨(show Arc c (c.atIndex i) (c.atIndex (i+d)) d from ⟨i,f.gap,rfl,rfl⟩).formula,
    by unfold defect;omega⟩
end Context
end Run

end Classification.General.Radix
