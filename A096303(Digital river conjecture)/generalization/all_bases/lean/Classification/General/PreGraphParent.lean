import Classification.General.PreGraphLow

/-! Every high record of the next order is observed after the chosen early cuts. A low cut excludes a hit of the full target, so the terminal must be a miss at its deadline. -/
namespace Classification.General.PreFast.FastGraph
open Matched Chain
open PreTerminal (Mark Seen Event)
variable {b h g k r F l i j q d n t K L U N W M lo hi u v s H T Y : Nat}
  {allow : Int → Prop} {p A π : Int} {x y : Nat → Nat} {c a e : Mark} {P : Mark → Prop}

def depth (b : Nat) := (23*b+39)/40-5

structure Parent (b h g L : Nat) (allow : Int → Prop) (c : Mark)
    (lo hi : Nat) (x : Nat → Nat) : Prop where
  run : Run b h g L allow lo hi x
  loss : 8*c.miss≤b*b^(h+1)
  event : Event (b*b^h) (b*b^(h+1)) lo hi x c

theorem Rules.parent (r : Rules b h g L allow P)
    (mem : vertex b (h+1) g L allow c) : ∃ lo hi x, Parent b h g L allow c lo hi x := by
  obtain ⟨_,_,loss,lo,hi,x,p,init,path,ok,ph,event⟩ := mem
  obtain ⟨A,U,st,_⟩ := r.data
  have small := st.small
  have := event.clock
  have run := r.wide.layer.make path ok ph event.ord (by omega)
    (by omega) event.below
  rw [Nat.pow_succ' (n:=h+1)] at loss event
  rw [Nat.pow_succ'] at event
  exact ⟨lo,hi,x,run,loss,by rwa [Nat.pow_succ' (n:=h)]⟩

namespace Parent
variable (a' : Parent b h g L allow c lo hi x)
include a'

theorem cuts (le : i≤depth b+2) : i*b^h≤hi := by
  have hb := a'.run.base
  have high := a'.event.value
  have low := a'.loss
  have small := a'.run.small
  have pos := Nat.pow_pos (n:=h+1) (by omega : 0<b)
  by_cases zero : i=0
  · simp [zero]
  apply Nat.le_of_not_gt;intro early
  have cap := a'.run.cap i (by omega) (by unfold depth at le;omega)
    _ a'.event.ord (Nat.le_refl _) (Nat.le_of_lt early)
  have w := Nat.mul_le_mul_right (b^(h+1)) (by unfold depth at le;omega : 8*i+1≤7*b)
  rw [Nat.succ_mul,Nat.mul_assoc 8,Nat.mul_assoc 7] at w
  omega

theorem behind (r : Rules b h g L allow P) (pos : 2≤i) (le : i≤depth b+2)
    (low : Low b h i lo x) : hi=b*b^h ∧ Continued b h b lo x P := by
  have hb := a'.run.base
  have floor := a'.cuts le
  have state := a'.event.value
  have size := a'.loss
  have time := a'.event.clock
  have lt : i+3≤b := by unfold depth at le;omega
  have prior : x hi < b*b^(h+1) := by
    apply Nat.lt_of_not_ge
    intro hit
    have bound : b*b^(h+1)=(i-1)*b^(h+1)+(b-i)*b^(h+1)+b^(h+1) := by
      rw [← Nat.add_mul,← Nat.succ_mul,show (i-1+(b-i)).succ=b by omega]
    have under (t : Nat) (l : lo≤t) (u : t<hi) : x t<b^(h+2) := by
      rw [Nat.pow_succ' (n:=h+1)];exact a'.event.below t l u
    obtain ⟨j,p,ord,start,path,ok,phase,top,back⟩ := a'.run.strip pos
      (by omega) floor low (by omega) under
    have stop : hi-i*b^h≤(b-i)*b^h := by rw [Nat.sub_mul];omega
    have high := (r.wide.cap path ok phase start top (by omega : 1≤b-i)
      (by omega) ord (Nat.le_refl _) stop).2 (by omega)
    rw [drop_eval x _ floor] at high
    have := a'.run.small
    have := Nat.pow_pos (n:=h+1) (by omega : 0<b)
    omega
  have kind := a'.event.kind
  have eq : hi=b*b^h := by omega
  subst hi
  have under (t : Nat) (l : lo≤t) (u : t<b*b^h) : x t<b^(h+2) := by
    rw [Nat.pow_succ' (n:=h+1)];exact a'.event.below t l u
  refine ⟨rfl,?_⟩
  apply Or.resolve_left (a'.run.after_low r (Nat.le_refl _) pos lt low under)
  intro small
  have cost := Nat.mul_lt_mul_of_pos_right
    (by unfold depth at le;omega : 8*(10*(i+2)+3*b)<70*b)
    (Nat.pow_pos (n:=h+1) (by omega : 0<b))
  rw [Nat.mul_assoc 8,Nat.mul_assoc 70] at cost
  omega
end Parent

end Classification.General.PreFast.FastGraph
