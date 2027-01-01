import Classification.General.PreInsideMinimum

/-! At an order of small graph loss, two traces of a common final phase cannot disagree through every admissible prefix. -/
namespace Classification.General.PreFast.Sync
open Matched Prices
variable {b g k h n l m i j J V K L d w t lo hi u v M H s q a T W C e B N U Y : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f f' : Nat → Nat → Nat}

open PreTerminal (Mark)
variable {F : Mark → Prop} {r : Obstruction.Row}

open FastGraph
open PreTag (roll stamp)
variable {c c' : Mark}

variable {P : Mark → Prop}

def Pair (b h d g L v : Nat) (allow : Int → Prop) (π : Int)
    (f f' : Nat → Nat → Nat) :=
  Six b h d g L allow f ∧ Six b h d g L allow f' ∧
  Aligned b h g allow f f' ∧ tagged b h g v π f ∧ tagged b h g v π f'

theorem combined (hr : r ∈ Obstruction.rows) (ok : Group r i π)
    (step : Jump r.b (period r))
    (digit : InnerDigit r.b d j m J) (pos : position r.b h d J L)
    (ready : Bounds r.b h g (Group r i))
    (rules : Rules r.b h g U (Group r i) P)
    (tab : PreNext.Table r i (g+1) T W N F) (large : N≤h)
    (fee : 10*(K+(d+2)+4)+3*r.b≤10*(r.b-5)) (top : K≤depth r.b)
    (gap : period r<K ∨ (period r<2*K ∧
      60+3*r.b≤10*(period r-Nat.gcd (period r) (r.b-1))))
    (loss : lost r.b g U (Group r i) h≤period r)
    (v : Nat) (all : ∀ y<period r, ∃ f f',
      Pair r.b h d g L (v+y*stride r.b) (Group r i) π f f' ∧ ¬Meet r.b h f f') :
    False := by
  let G := FastGraph.transfer r.b h g U (Group r i)
  have pay (y : Nat) (small : y<period r) :
      ∃ c t, G.ends K c ∧ d-1≤t ∧ 10*t<10*(d+5)+3*r.b ∧
        roll r.b ((v+y*stride r.b)*r.b^(h+1)+t*r.b^h) (stamp r.b (g+1:Nat) c)=π%↑(r.b-1) := by
    obtain ⟨f,f',⟨left,right,align,tag,tag'⟩,bad⟩ := all y small
    by_cases first : GoodInput r.b h d 3 (f 3 0)
    · have no := fun second => bad (meet digit ready pos left right align tab large first second)
      exact right.pay digit ready.keep tag' no rules fee
    exact left.pay digit ready.keep tag first rules fee
  have le : G.loss K≤period r := Nat.le_trans (G.monotone top) loss
  obtain ⟨c,t,one,_⟩ := pay 0 (periods hr).1
  rcases gap with too|both
  · have fin : Chain.Bounded (G.ends K) := (G.fin K).sub (fun _ h => h.1)
    obtain ⟨xs,l,h⟩ := fin.cover
    have positive : 0<xs.length := by
      have hc := h c one
      cases xs with
      | nil => simp at hc
      | cons => simp
    have charge := Nat.le_trans (Nat.le_mul_of_pos_right K
      (by omega : 0<Chain.card (G.ends K))) G.charge
    omega
  apply no_cycle (p:=stamp r.b (g+1:Nat) c) (v:=v) (d:=d) hr ready.setup.long ok step both.2
  intro y l
  obtain ⟨a,s,other,low,high,tag⟩ := pay y l
  have eq := ChainEnd.unique (Nat.lt_of_le_of_lt le both.1) one other
  subst a
  exact ⟨s,low,high,tag⟩

end Classification.General.PreFast.Sync
