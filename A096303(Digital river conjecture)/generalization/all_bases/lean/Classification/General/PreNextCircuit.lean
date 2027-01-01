import Classification.General.PreTagWindow

/-! The part of the collision argument independent of the launch.
To keep the original ordinary-record statement unchanged we extract
the permutation argument with just three hypotheses. In particular
nothing requires a signed launch to be an ordinary record at the
same price. -/
namespace Classification.General.PreNext
open PreTerminal (Mark Event Link agree)
open PreTag

structure Circuit (b a N : Nat) (P : Mark → Prop) : Prop where
  kind : ∀ {c}, P c → c.miss=0 ∨ (c.lead=0 ∧ c.gain=0)
  lead : ∀ {c}, P c → c.lead ≤ b^N
  turn : ∀ k ≥ N, Permutes b a k P

variable {b a k N t : Nat} {P : Mark → Prop} {c y z : Mark} {x f : Nat → Nat}

private theorem final_eq {A : Int} {J Z s u : Nat} {v : Mark}
    (left : Event J Z t s x z) (right : Event J Z t u f v)
    (path : ExactPortion b A t s x) (run : ExactPortion b A t u f) (same : x t=f t) :
    z=v := by
  have := left.time right path run same
  have := right.time left run path same.symm
  have : u=s := by omega
  subst u
  have := agree path run same left.ord (Nat.le_refl _)
  have lt := left.clock
  have rt := right.clock
  have lv := left.value
  have rv := right.value
  have l := left.kind
  have r := right.kind
  have eq : ∀ z v : Mark, z.lead=v.lead → z.gain=v.gain → z.miss=v.miss → z=v := by
    rintro ⟨u,w,d⟩ ⟨u',w',d'⟩
    simp only [Mark.mk.injEq]
    exact fun a e f => ⟨a,e,f⟩
  apply eq <;> omega

private theorem event_restrict {J Z lo hi : Nat} (e : Event J Z lo hi x c)
    (left : lo ≤ t) (right : t ≤ hi) : Event J Z t hi x c :=
  ⟨right,e.clock,e.value,e.kind,fun u l r => e.below u (Nat.le_trans left l) r⟩

namespace Circuit
variable (h : Circuit b a N P)
include h

private theorem extend (hb : 2 ≤ b) (hk : N+3 ≤ k) (pc : P c) :
    ∃ x, Window b a k c x ∧ ∃ s z, T b k+3 ≤ s ∧ P z ∧ Link b a k c z ∧
      ExactPortion b a (T b k-c.lead) s x ∧ Event (b*b^k) (b*b^(k+1)) (T b k-c.lead) s x z := by
  obtain ⟨z,pz,edge⟩ := (h.turn k (by omega)).next c pc
  have cp := h.lead pc
  have zp := h.lead pz
  have bound : b^N+3 ≤ b^k := by
    have factor : 4 ≤ b^3 := Nat.le_trans (by decide : 4 ≤ 2^3) (Nat.pow_le_pow_left hb _)
    have large := Nat.pow_le_pow_right (by omega : 0 < b) hk
    rw [Nat.pow_add] at large
    have := Nat.mul_le_mul_left (b^N) factor
    have := Nat.pow_pos (n:=N) (by omega : 0 < b)
    omega
  obtain ⟨lo,s,x,time,value,run,event⟩ := edge
  have first : T b k-c.lead=lo := by unfold T; omega
  have stop : T b k+3 ≤ s := by
    have := event.clock
    unfold T
    rw [Nat.sub_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_left (b^k) (by omega : 0 < b)
    omega
  refine ⟨x,⟨by omega,by rw [first]; exact value,by
    rw [first]; exact run.restrict (Nat.le_refl _) stop⟩,s,z,stop,pz,
    ⟨lo,s,x,time,value,run,event⟩,by rwa [first],by rwa [first]⟩

theorem separate (hb : 2 ≤ b) (hk : N+3 ≤ k) (pc : P c) (py : P y) (ne : c ≠ y) :
    ∃ x f, Window b a k c x ∧ Window b a k y f ∧ Apart b k c y x f := by
  obtain ⟨x,l,s,z,ls,pz,e,run,u⟩ := h.extend hb hk pc
  obtain ⟨f,r,t,w,lt,pw,d,path,v⟩ := h.extend hb hk py
  refine ⟨x,f,l,r,?_⟩
  intro j lj rj top same
  have eq := final_eq (event_restrict u lj (by omega)) (event_restrict v rj (by omega))
    (run.restrict lj (Nat.le_refl _)) (path.restrict rj (Nat.le_refl _)) same
  subst w
  exact ne ((h.turn k (by omega)).injective pc py e d)

end Circuit

/-- An ordinary first-speed table also satisfies the weaker
interface for comparison with a signed table. -/
theorem ordinaryCircuit {L U : Nat} {allow : Int → Prop}
    (table : PreTag.Fixed b a allow L U N P) : Circuit b a N P :=
  ⟨fun {_} => table.kind,fun {_} => table.lead,table.turn⟩

end Classification.General.PreNext
