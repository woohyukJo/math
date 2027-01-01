import Classification.General.PreGraphParent

/-! The first-price records pay for all exceptional vertices at once. Every other vertex is the continuation of an element of the fixed-depth image. -/
namespace Classification.General.PreFast.FastGraph
open Matched Chain
open PreTerminal (Mark Seen Event)
variable {b h g k r F l i j q d n t K L U N W M lo hi u v s H T Y : Nat}
  {allow : Int → Prop} {p A π : Int} {x y : Nat → Nat} {c a e : Mark} {P : Mark → Prop}

def TailAt (b h g i j : Nat) (a c : Mark) :=
  ∃ t u x, t+a.lead=i*b^h ∧ x t+a.miss=j*b^(h+1)+a.gain ∧
    ExactPortion b (g+1:Nat) t u x ∧ Event (b*b^h) (b*b^(h+1)) t u x c

theorem TailAt.unique (one : TailAt b h g i j a c) (two : TailAt b h g i j a e) : c=e := by
  obtain ⟨t,u,x,l,r,f,ev⟩ := one
  obtain ⟨s,v,y,o,m,w,ey⟩ := two
  have eq : s=t := by omega
  subst s
  exact mark_eq ev ey f w (by omega)

theorem Parent.tail (z : Parent b h g L allow c lo hi x)
    (lt : lo≤t) (rt : t≤hi) (time : t+a.lead=i*b^h) (state : x t+a.miss=j*b^(h+1)+a.gain) :
    TailAt b h g i j a c :=
  ⟨t,hi,x,time,state,z.run.path.restrict lt (Nat.le_refl _),rt,z.event.clock,z.event.value,
    z.event.kind,fun k l h => z.event.below k (by omega) h⟩

theorem Rules.link (r' : Rules b h g L allow P) (small : Fits P u) :
    Chain.Link (transfer b h g L allow) (transfer b (h+1) g L allow) (depth b) u := by
  let early := fun c => ∃ a, P a ∧ TailAt b h g b (b-1) a c
  have few : Fits early u := small.map (R:=TailAt b h g b (b-1))
    (fun _ h => h) (fun _ _ _ _ _ _ l r => l.unique r)
  apply Chain.link (J:=TailAt b h g (depth b+2) (depth b+2)) few
  · intro c mem
    obtain ⟨lo,hi,x,z⟩ := r'.parent mem
    by_cases low : ∃ i, 2≤i ∧ i≤depth b+2 ∧ Low b h i lo x
    · obtain ⟨i,l,v,fail⟩ := low
      obtain ⟨eq,t,a,left,right,present,time,state,_⟩ := z.behind r' l v fail
      exact .inl ⟨a,present,z.tail left (by omega) time state⟩
    have hb := z.run.base
    have last := z.cuts (Nat.le_refl _)
    obtain ⟨a,⟨_,t,event⟩,image⟩ := z.run.climb (by unfold depth;omega) last
      (fun i l v => Classical.byContradiction (fun none => low ⟨i,l,v,none⟩))
    have time := event.clock
    exact .inr ⟨a,image,z.tail event.ord (by omega) time event.value⟩
  exact fun _ _ _ _ _ _ l r => l.unique r

end Classification.General.PreFast.FastGraph
