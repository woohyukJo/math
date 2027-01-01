import Classification.General.RadixRunStrip

/-! A small start is charged to the high representative immediately before it. Two such starts exhaust the available parity class. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

namespace Run
variable {P : Nat → Prop}

structure Mark (c : Orbit b) (S E j : Nat) : Prop where
  left : S≤j
  right : j+1<E
  high : b-1<2*c.atIndex j
  small : c.atIndex (j+1)≤3

namespace Context
variable (a : Context c G S E R)
include a

theorem at_most_two (p : Mark c S E i) (q : Mark c S E j) (r : Mark c S E k)
    (ij : i<j) (jk : j<k) : False := by
  have := a.distinct p.left ij (by have := q.right;omega)
  have := a.distinct q.left jk (by have := r.right;omega)
  have := a.distinct p.left (Nat.lt_trans ij jk) (by have := r.right;omega)
  have pair (t : Nat) (m : Mark c S E t) :
      b-1<2*c.atIndex t ∧ 2*c.atIndex t≤b-1+3 := by
    have := m.high
    have := m.small
    have := c.step t;omega
  have := pair i p
  have := pair j q
  have := pair k r
  omega

theorem advance (left : S≤i) (h : Last c i) :
    E≤i+R ∨ (∃ j, i<j ∧ j+1≤i+R ∧ Mark c S E j) ∨ ∃ d, Step c S E i d := by
  obtain ⟨d,long,le,gap⟩ := h.next a.radix
  by_cases ending : E≤i+d
  · exact .inl (by omega)
  by_cases low : c.atIndex (i+d)≤3
  · refine .inr (.inl ⟨i+(d-1),by omega,by omega,by omega,by omega,
      gap.high _ (by omega) (by omega),?_⟩)
    rwa [show i+(d-1)+1=i+d by omega]
  exact .inr (.inr ⟨d,left,by omega,gap,long,by omega⟩)

theorem resume_at (p : Mark c S E i) :
    ∃ j, i<j ∧ j<i+1+R ∧ Last c j := by
  have := p.small
  have := a.base
  obtain ⟨k,lt,last,_⟩ := final_zero a.radix (by omega : 2*c.atIndex (i+1)<b-1)
  exact ⟨i+1+k,by omega,by omega,last⟩

theorem following (p : Mark c S E i) (ij : i<j) (fit : j<i+1+R)
    (s : Step c S E j d) : defect b (c.atIndex (j+d))≤4*R+2 := by
  have := a.length s.gap
  have := s.long
  have := s.endAt
  have := p.left
  have := p.high
  have high := s.gap.high (d-1) (by omega) (by omega)
  have eq : j+(d-1)+1=j+d := by omega
  have endp := a.strip.end_price (by omega : S≤j+(d-1)) (by omega) high
    (by rw [eq];exact s.big)
  rw [eq] at endp
  have start := a.strip.start_price p.left (by omega) (.inr p.small)
  have budget := a.strip.bound p.left (by omega : i+(j+(d-1)-i)<E)
  rw [Nat.add_sub_of_le (by omega : i≤j+(d-1))] at budget
  unfold defect;omega
end Context
end Run

end Classification.General.Radix
