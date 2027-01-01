import Classification.General.PreNextCollide
import Classification.General.PreNextFixed

/-! A signed launch has the same raw residue and deadline tag as
its absolute endpoint. This makes the permutation a circuit with
stable tags, so the two collision arguments apply. -/
namespace Classification.General.PreNext
open PreTerminal (Mark)
open Matched PreTag

variable {r : Obstruction.Row} {b a T W N k t i j : Nat} {p : Int}
    {x : Nat → Int} {c : Mark} {P : Mark → Prop} {allow : Int → Prop}

theorem Stage.normal (s : Stage b a allow T W k) (run : Launch b a k p x) (ok : allow p)
    (event : At b k x t c) : Chart.Normal b a ⟨t,nat x t⟩ p := by
  rw [nat,Int.toNat_of_nonneg (s.details run ok event).1]
  exact run.steps.normal s.hb run.normal (at_le event)

theorem Stage.tag (s : Stage b a allow T W k) (run : Launch b a k p x) (ok : allow p)
    (event : At b k x t c) : stamp b a c=roll b (b^k) p := by
  have state := event.value
  rw [Nat.pow_succ'] at state
  exact atCut s.hb event.clock state (s.normal run ok event)

theorem Fixed.circuit (fixed : Fixed b a allow N P) : Circuit b a N P := by
  refine ⟨?_,?_,fixed.turn⟩
  · intro c pc
    obtain ⟨_,_,_,_,_,event⟩ := (fixed.same N (Nat.le_refl _) c).mp pc
    exact event.kind
  intro c pc
  obtain ⟨_,_,_,_,_,event⟩ := (fixed.same N (Nat.le_refl _) c).mp pc
  have := event.clock
  omega

namespace Fixed
variable (fixed : Fixed r.b a (Group r i) N P)
include fixed

theorem tagged (s : Stage r.b a (Group r i) T W N) : Tagged r a N P := by
  refine ⟨fixed.circuit,?_⟩
  intro c pc
  obtain ⟨_,x,t,⟨j,hj,rfl⟩,run,event⟩ := (fixed.same N (Nat.le_refl _) c).mp pc
  have state := event.value
  rw [Nat.pow_succ'] at state
  have norm := s.normal run ⟨j,hj,rfl⟩ event
  have eq := (raw_eq s.hb event.clock state a).trans norm
  exact ⟨t+j,eq.trans (roll_value _ _ _)⟩

theorem orbit (hr : r ∈ Obstruction.rows) (s : Stage r.b a (Group r i) T W N) (pc : P c) :
    ∃ j, j%r.groups=i ∧ stamp r.b a c=label r j := by
  obtain ⟨_,x,t,⟨j,hj,rfl⟩,run,event⟩ := (fixed.same N (Nat.le_refl _) c).mp pc
  have eq := s.tag run ⟨j,hj,rfl⟩ event
  refine ⟨r.b^N+j,?_,eq.trans (roll_value _ _ _)⟩
  rw [← Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd (Obstruction.groups_dvd_width hr s.long),
    Nat.zero_add]
  exact hj

theorem uniform (hr : r ∈ Obstruction.rows) (s : Stage r.b a (Group r i) T W N)
    {l m : Nat} (source : l%r.groups=i) (target : m%r.groups=i) :
    ∃ f, Motion (Fiber r a P l) (Fiber r a P m) f := by
  obtain ⟨u,step⟩ := reach hr s.long (source.trans target.symm)
  obtain ⟨f,move,eq⟩ := (fixed.turn N (Nat.le_refl _)).iterate s.hb u
  have aim : roll r.b (u*r.b^N) (label r l) = label r m :=
    (roll_label _ _ _).trans (label_eq hr step)
  refine ⟨f,fun x hx => ⟨move.moves x hx.1,?_⟩,fun {_ _} left right => move.one left.1 right.1,?_⟩
  · rw [eq x hx.1,hx.2,aim]
  intro y hy
  obtain ⟨x,px,rfl⟩ := move.onto y hy.1
  obtain ⟨j,_,tag⟩ := fixed.orbit hr s px
  have current := hy.2
  rw [eq x px,tag,← aim] at current
  exact ⟨x,⟨px,tag.trans (cancel_label hr current)⟩,rfl⟩

theorem allTags (hr : r ∈ Obstruction.rows) (s : Stage r.b a (Group r i) T W N)
    (target : j%r.groups=i) : ∃ c, Fiber r a P j c := by
  obtain ⟨c,present⟩ := s.nonempty (p:=↑(2^j*r.x:Nat)) ⟨j,target,rfl⟩
  have pc := (fixed.same _ (Nat.le_refl _) _).mpr present
  obtain ⟨l,start,tag⟩ := fixed.orbit hr s pc
  obtain ⟨f,move⟩ := fixed.uniform hr s start target
  exact ⟨f c,move.moves c ⟨pc,tag⟩⟩

theorem single (hr : r ∈ Obstruction.rows) (s : Stage r.b a (Group r i) T W N)
    (missing : ¬ Full r i a P) : Single r.b a P := by
  intro x y px py same
  by_cases eq : x=y
  · exact eq
  apply False.elim
  apply missing
  intro j hj
  obtain ⟨m,hm,xm⟩ := fixed.orbit hr s px
  obtain ⟨f,move⟩ := fixed.uniform hr s hm hj
  have first : Fiber r a P m x := ⟨px,xm⟩
  have second : Fiber r a P m y := ⟨py,same.symm.trans xm⟩
  have u := move.moves x first
  have v := move.moves y second
  by_cases l : PreTag.Zero (f x)
  · exact ⟨_,u,l⟩
  by_cases r : PreTag.Zero (f y)
  · exact ⟨_,v,r⟩
  exact False.elim (eq (move.one first second ((fixed.tagged s).thin hr u.1 v.1 l r (u.2.trans v.2.symm))))

end Fixed
end Classification.General.PreNext
