import Classification.General.PreGraphOuter

/-! Integer data for the two levels of window selection. Use a common prefix of each digit list, starting at three outside and at five inside. -/
namespace Classification.General.PreFast.Prices
open Sync FastGraph
variable {b g h L n u K W B J i d m j e k r : Nat}

structure Cell where
  clock : Nat
  cap : Nat
  extra : Nat

structure InnerDigit (b d j m J : Nat) : Prop where
  min : 5≤d
  top : d<b/3
  range : 4*(b-d+7)>3*(b-1)+16
  pos : 1≤J
  small : 100*J≤29*b
  time : Timing b d 5 j m
  endTime : Limit b d 2 (14*b/25+J+3) m
  window : Grid.Valid b 4 0 5 (b-d-6) (b-d) false

def timing (b d a j m : Nat) : Bool :=
  decide (a≤b-d ∧ Grid.Valid b a 0 j (moderate b) (b-d) false ∧
    Grid.Valid b a 0 (j+1) 1 (b-d) false ∧ Grid.Valid b a j b 1 m true ∧
    m≤moderate b ∧ m≤b-d)

def limit (b d a j m : Nat) : Bool :=
  decide (Grid.Valid b a 0 j m (b-d) false ∧
    Grid.Valid b a 0 (j+1) 1 (b-d) false ∧ b≤2*j)

def outer (b d : Nat) (c : Cell) : Bool :=
  decide (3≤d ∧ d<b/4) && timing b d (d+3) c.clock c.cap &&
    limit b d d (delay b d) c.cap &&
    decide (Grid.Valid b (d+2) 0 (d+2) (b-d-(d+2)-c.extra) (b-d) false)

def inner (b d : Nat) (c : Cell) : Bool :=
  decide (5≤d ∧ d<b/3 ∧ 4*(b-d+7)>3*(b-1)+16 ∧ 1≤c.extra ∧ 100*c.extra≤29*b) &&
    timing b d 5 c.clock c.cap && limit b d 2 (14*b/25+c.extra+3) c.cap &&
    decide (Grid.Valid b 4 0 5 (b-d-6) (b-d) false)

theorem timing_ok (ok : timing b d k j m=true) : Timing b d k j m := by
  obtain ⟨a,z,l,s,f,w⟩ := of_decide_eq_true ok
  exact ⟨a,z,l,s,f,w⟩

theorem limit_ok (ok : limit b d k j m=true) : Limit b d k j m := by
  obtain ⟨a,z,l⟩ := of_decide_eq_true ok
  exact ⟨a,z,l⟩

theorem outer_ok {c : Cell} (ok : outer b d c=true) : OuterDigit b d c.clock c.cap c.extra := by
  simp only [outer,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1.1,ok.1.1.1.2,timing_ok ok.1.1.2,limit_ok ok.1.2,ok.2⟩

theorem inner_ok {c : Cell} (ok : inner b d c=true) : InnerDigit b d c.clock c.cap c.extra := by
  simp only [inner,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨a,h,l,p,f⟩,s⟩,w⟩,r⟩ := ok
  exact ⟨a,h,l,p,f,timing_ok s,limit_ok w,r⟩

def get (xs : List Cell) (i : Nat) := xs[i]?.getD ⟨0,0,0⟩

structure Row where
  base : Nat
  outside : List Cell
  inside : List Cell

def Row.valid (r : Row) : Bool :=
  (List.range r.outside.length).all (fun i => outer r.base (i+3) (get r.outside i)) &&
  (List.range r.inside.length).all (fun i => inner r.base (i+5) (get r.inside i))

structure Choice where
  period : Nat
  outerCount : Nat
  depth : Nat
  bins : Nat
  weight : Nat
  innerCount : Nat
  paid : Nat

def length (r : Row) : Nat → Nat
  | 0 => 0
  | n+1 => length r n + ((get r.inside n).extra+n)

def Choice.valid (x : Choice) (r : Row) : Bool :=
  let b := r.base
  let u := x.period
  decide (0<u ∧ u≤(b-1)/2 ∧ x.outerCount≤r.outside.length ∧
    x.depth≤FastGraph.depth b ∧ x.bins*(x.weight-1)<x.outerCount ∧
    x.innerCount≤r.inside.length ∧ x.paid≤FastGraph.depth b ∧
    (u<x.paid ∨ (u<2*x.paid ∧ 60+3*b≤10*(u-Nat.gcd u (b-1)))) ∧
    b*(b-1)*u<x.depth*x.weight*length r x.innerCount) &&
  (List.range x.outerCount).all (fun i =>
    let d := i+3
    let e := (get r.outside i).extra
    decide (10*(x.depth+(d+e)+4)+3*b≤10*steps b d ∧
      10*(d+e+1)+3*b≤10*(x.bins*u))) &&
  (List.range x.innerCount).all (fun i => decide (10*(x.paid+(i+5+2)+4)+3*b≤10*(b-5)))

end Classification.General.PreFast.Prices
