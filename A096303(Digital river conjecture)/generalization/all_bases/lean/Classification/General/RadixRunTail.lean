import Classification.General.RadixRunWindow
import Classification.General.RadixRunMark

/-! Beyond a small start, at most two nonsmall starts can precede the end, and a second small start can occur only before that second nonsmall start. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

namespace Run
variable {P : Nat → Prop}

namespace Context
variable (a : Context c G S E R)
include a

theorem tail_or_mark (p : Mark c S E i) :
    E≤i+1+4*R ∨ ∃ j, i<j ∧ j≤i+3*R ∧ Mark c S E j := by
  obtain ⟨k,ik,fit,last⟩ := a.resume_at p
  have := p.left
  rcases a.advance (by omega) last with end1|⟨j,lt,le,q⟩|⟨d,s⟩
  · exact .inl (by omega)
  · exact .inr ⟨j,by omega,by omega,q⟩
  have := a.length s.gap
  rcases a.advance (by omega) (a.last s) with end2|⟨j,lt,le,q⟩|⟨r,t⟩
  · exact .inl (by omega)
  · exact .inr ⟨j,by omega,by omega,q⟩
  have := a.length t.gap
  have := a.stop t (a.following p ik fit s)
  exact .inl (by omega)

theorem marked (p : Mark c S E i) : E≤i+1+7*R := by
  rcases a.tail_or_mark p with ending|⟨j,ij,le,q⟩
  · omega
  rcases a.tail_or_mark q with ending|⟨k,jk,_,r⟩
  · omega
  exact False.elim (a.at_most_two p q r ij jk)

theorem tail (left : S≤i) (last : Last c i) : E≤i+8*R ∨ ∃ d, Step c S E i d := by
  rcases a.advance left last with h|⟨_,_,_,p⟩|s
  · exact .inl (by omega)
  · have := a.marked p
    exact .inl (by omega)
  exact .inr s
end Context
end Run

end Classification.General.Radix
