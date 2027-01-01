import Classification.General.PreTagList

/-! An ordinary segment through three clocks beyond the starting
cut. Once the lists have stabilized, two such segments of distinct
marks cannot merge before the fourth clock. -/
namespace Classification.General.PreTag
open PreTerminal Matched

def T (b k : Nat) := (b-1)*b^k
def Y (b k : Nat) := (b-1)*b^(k+1)
def H (b k : Nat) := (b-1)*k
def F (b n : Nat) := n+digits b n

structure Window (b a k : Nat) (c : Mark) (x : Nat → Nat) : Prop where
  room : c.lead+3 ≤ b^k
  state : x (T b k-c.lead)+c.miss=Y b k+c.gain
  path : ExactPortion b a (T b k-c.lead) (T b k+3) x

def Apart (b k : Nat) (c y : Mark) (x f : Nat → Nat) :=
  ∀ t, T b k-c.lead ≤ t → T b k-y.lead ≤ t → t ≤ T b k+3 → x t ≠ f t

variable {b k L U N a t j : Nat} {r : Obstruction.Row} {i : Nat}
  {allow : Int → Prop} {P : Mark → Prop} {c y z : Mark} {x f : Nat → Nat}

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

namespace Fixed
variable (h : Fixed b a allow L U N P)
include h

theorem kind (pc : P c) : c.miss=0 ∨ (c.lead=0 ∧ c.gain=0) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,event⟩ := (h.same N (Nat.le_refl _) _).mp pc
  exact event.kind

theorem lead (pc : P c) : c.lead ≤ b^N := by
  obtain ⟨_,_,_,_,_,_,_,_,_,event⟩ := (h.same N (Nat.le_refl _) _).mp pc
  have := event.clock
  omega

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

end Fixed

theorem time_large (hb : 2 ≤ b) (k : Nat) : b^k ≤ T b k :=
  Nat.le_mul_of_pos_left _ (by omega)

theorem space_large (hb : 2 ≤ b) (k : Nat) : b^(k+1) ≤ Y b k :=
  Nat.le_mul_of_pos_left _ (by omega)

theorem Window.phase (w : Window b a k c x) (hb : 2 ≤ b) (late : j ≤ 3) :
    Chart.phase a ⟨T b k+j,x (T b k+j)⟩ % ↑(b-1) = roll b j (stamp b a c) := by
  have room := w.room
  have := time_large hb k
  have clock : T b k-c.lead+c.lead=T b k := by omega
  have state := w.state
  rw [Y,Nat.pow_succ',Nat.mul_left_comm] at state
  have inTag := raw_eq hb clock state a
  have front := advance hb (w.path.restrict (Nat.le_refl _) (by omega : T b k+j ≤ T b k+3))
    (by omega)
  rw [front,show T b k+j-(T b k-c.lead)=j+c.lead by omega,stamp,roll_add]
  exact roll_congr inTag.symm _

end Classification.General.PreTag
