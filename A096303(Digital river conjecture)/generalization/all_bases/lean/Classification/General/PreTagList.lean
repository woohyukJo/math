import Classification.General.PreTagPhase

/-! The induced maps on the tag fibers are genuine bijections.
In particular a bound proved on one fiber holds on all fibers. -/
namespace Classification.General.PreTag
open PreTerminal Matched

structure Motion (A B : Mark → Prop) (f : Mark → Mark) : Prop where
  moves : ∀ c, A c → B (f c)
  one : ∀ {c y}, A c → A y → f c = f y → c=y
  onto : ∀ y, B y → ∃ c, A c ∧ f c=y

def Fiber (r : Obstruction.Row) (g : Int) (P : Mark → Prop) (j : Nat) (c : Mark) :=
  P c ∧ stamp r.b g c = label r j

def Zero (c : Mark) := c.lead=0 ∧ c.miss=0

def Thin (b : Nat) (g : Int) (P : Mark → Prop) : Prop :=
  ∀ {c y}, P c → P y → ¬ Zero c → ¬ Zero y → stamp b g c=stamp b g y → c=y

def Single (b : Nat) (g : Int) (P : Mark → Prop) : Prop :=
  ∀ {c y}, P c → P y → stamp b g c=stamp b g y → c=y

def Full (r : Obstruction.Row) (i : Nat) (g : Int) (P : Mark → Prop) : Prop :=
  ∀ j, j%r.groups=i → ∃ c, Fiber r g P j c ∧ Zero c

variable {R₀ : Nat}
variable {b k L U N i j m n : Nat} {g : Int} {P A B C : Mark → Prop} {c y : Mark}
    {r : Obstruction.Row} {f f' : Mark → Mark}

theorem Motion.comp (a : Motion A B f) (e : Motion B C f') :
    Motion A C (fun x => f' (f x)) := by
  refine ⟨fun x px => e.moves _ (a.moves x px),
    fun {_ _} h h' same => a.one h h' (e.one (a.moves _ h) (a.moves _ h') same),?_⟩
  intro y hy
  obtain ⟨u,hu,rfl⟩ := e.onto y hy
  obtain ⟨x,hx,rfl⟩ := a.onto u hu
  exact ⟨x,hx,rfl⟩

theorem Permutes.asFunction (turn : Permutes b g k P) :
    ∃ f, Motion P P f ∧ ∀ c, P c → Link b g k c (f c) := by
  classical
  let f (c : Mark) := if h : P c then Classical.choose (turn.next c h) else c
  have eq (c : Mark) (h : P c) : P (f c) ∧ Link b g k c (f c) := by
    rw [show f c=Classical.choose (turn.next c h) by unfold f; rw [dif_pos h]]
    exact Classical.choose_spec (turn.next c h)
  refine ⟨f,⟨fun x px => (eq x px).1,?_,?_⟩,fun x px => (eq x px).2⟩
  · intro x y px py same
    have first := (eq x px).2
    rw [same] at first
    exact turn.injective px py first (eq y py).2
  intro y py
  obtain ⟨x,px,edge⟩ := turn.prev y py
  exact ⟨x,px,Link.unique (eq x px).2 edge⟩

theorem Permutes.iterate (turn : Permutes b g k P) (hb : 2 ≤ b) (n : Nat) :
    ∃ f, Motion P P f ∧ ∀ c, P c → stamp b g (f c)=roll b (n*b^k) (stamp b g c) := by
  induction n with
  | zero =>
    refine ⟨id,⟨fun _ h => h,fun {_ _} _ _ h => h,fun x px => ⟨x,px,rfl⟩⟩,?_⟩
    intro x _
    change stamp b g x = _
    rw [Nat.zero_mul,stamp,roll_add,Nat.zero_add]
  | succ n ih =>
    obtain ⟨f,motion,eq⟩ := ih
    obtain ⟨step,move,edge⟩ := turn.asFunction
    refine ⟨_,motion.comp move,?_⟩
    intro x px
    rw [transport hb (edge _ (motion.moves _ px)),eq x px,roll_add,Nat.succ_mul,
      Nat.add_comm (n*b^k)]

theorem cancel_tower (hr : Tower r R₀) (same : roll r.b n (label r i) =
    roll r.b n (label r j)) : label r i = label r j := by
  rw [roll_label,roll_label,label,label] at same
  exact tower_label hr (hr.cancel (Int.ofNat_inj.mp same))

theorem cancel_label (hr : r ∈ Obstruction.rows) (same : roll r.b n (label r i) =
    roll r.b n (label r j)) : label r i = label r j :=
  cancel_tower (checked hr) same

namespace Fixed
variable (h : Fixed r.b g (Group r i) L U N P)
include h

theorem orbit_at (hr : Tower r R₀) (present : P c) :
    ∃ j, j%r.groups=i ∧ stamp r.b g c=label r j :=
  tower_orbit hr (by omega : R₀ ≤ N+R₀) ((h.same (N+R₀) (by omega) c).mp present)

theorem orbit (hr : r ∈ Obstruction.rows) (present : P c) :
    ∃ j, j%r.groups=i ∧ stamp r.b g c=label r j := h.orbit_at (checked hr) present

/-- Equal multiplicity, expressed as a bijection without choosing an
enumeration of the stabilized list. -/
theorem uniform (hr : Tower r R₀)
    (a : m%r.groups=i) (e : n%r.groups=i) :
    ∃ f, Motion (Fiber r g P m) (Fiber r g P n) f := by
  let k := N+R₀
  have hb := hr.large
  obtain ⟨u,step⟩ := hr.jump (by unfold k; omega : R₀ ≤ k) (a.trans e.symm)
  obtain ⟨f,move,eq⟩ := (h.turn k (by unfold k; omega)).iterate (by omega) u
  have target : roll r.b (u*r.b^k) (label r m) = label r n :=
    (roll_label _ _ _).trans (tower_label hr step)
  refine ⟨f,fun x hx => ⟨move.moves x hx.1,?_⟩,
    fun {_ _} l r => move.one l.1 r.1,?_⟩
  · rw [eq x hx.1,hx.2,target]
  intro y hy
  obtain ⟨x,px,rfl⟩ := move.onto y hy.1
  obtain ⟨j,_,tag⟩ := h.orbit_at hr px
  have current := hy.2
  rw [eq x px,tag,← target] at current
  exact ⟨x,⟨px,tag.trans (cancel_tower hr current)⟩,rfl⟩

theorem allTags (hr : Tower r R₀) (nonempty : ∃ c, P c)
    (hj : j%r.groups=i) : ∃ c, Fiber r g P j c := by
  obtain ⟨x,px⟩ := nonempty
  obtain ⟨m,hm,tag⟩ := h.orbit_at hr px
  obtain ⟨f,move⟩ := h.uniform hr hm hj
  exact ⟨f x,move.moves x ⟨px,tag⟩⟩

theorem single_of_missing (hr : Tower r R₀) (thin : Thin r.b g P)
    (missing : ¬ Full r i g P) : Single r.b g P := by
  intro x y px py same
  by_cases eq : x=y
  · exact eq
  apply False.elim
  apply missing
  intro j hj
  obtain ⟨m,hm,xm⟩ := h.orbit_at hr px
  obtain ⟨f,move⟩ := h.uniform hr hm hj
  have first : Fiber r g P m x := ⟨px,xm⟩
  have second : Fiber r g P m y := ⟨py,same.symm.trans xm⟩
  have u := move.moves x first
  have v := move.moves y second
  by_cases l : Zero (f x)
  · exact ⟨_,u,l⟩
  by_cases r : Zero (f y)
  · exact ⟨_,v,r⟩
  exact False.elim (eq (move.one first second (thin u.1 v.1 l r (u.2.trans v.2.symm))))

end Fixed
end Classification.General.PreTag
