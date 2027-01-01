import Classification.General.PreGraphTower

/-! An intermediate final height forces all early cuts to be high, but the penultimate cut must be low. This argument uses no asymptotic density. -/
namespace Classification.General.PreFast.FastGraph
open Matched Chain
open PreTerminal (Mark Seen Event)
variable {b h g k r F l i j q d n t K L U N W M lo hi u v s H T Y : Nat}
  {allow : Int → Prop} {p A π : Int} {x y : Nat → Nat} {c a e : Mark} {P : Mark → Prop}

open Sync (Passage)

structure Middle (b h g n l u : Nat) (allow : Int → Prop)
    (p : Int) (lo : Nat) (x : Nat → Nat) : Prop where
  passage : Passage b h g n allow p lo x
  short : n≤b
  loss : 2≤l
  low : (n-u)*b^(h+1)<x (n*b^h)
  high : x (n*b^h)<(n-l)*b^(h+1)

namespace Middle
variable (m : Middle b h g n l u allow p lo x) (r' : Rules b h g L allow P)
include m

theorem digits : l<n := by
  apply Nat.lt_of_not_ge;intro no
  have := m.high
  rw [Nat.sub_eq_zero_of_le no,Nat.zero_mul] at this;omega

theorem short_end : x (n*b^h)+b^(h+1)<n*b^(h+1) := by
  have := m.digits
  have := m.loss
  have high := Nat.mul_le_mul_right (b^(h+1)) (by omega : n-l+1≤n)
  rw [Nat.succ_mul] at high
  have := m.high
  omega

theorem behind : x (n*b^h)+b^(h+1)<(n-1)*b^(h+1) := by
  have := m.digits
  have := m.loss
  have high := Nat.mul_le_mul_right (b^(h+1)) (by omega : n-l+1≤n-1)
  rw [Nat.succ_mul] at high
  have := m.high
  omega

include r'
theorem under (a : lo≤t) (v : t≤n*b^h) : x t<b^(h+2) := by
  have := m.loss
  have := m.digits
  rw [Nat.pow_succ' (n:=h+1)]
  exact Nat.lt_of_lt_of_le (m.passage.below r'.wide.layer.base r'.wide.layer.keep
    m.short (by omega) m.short_end a v) (Nat.mul_le_mul_right _ m.short)

theorem run : Run b h g L allow lo (n*b^h) x := by
  have stop : n*b^h≤b^(h+1) := by
    rw [Nat.pow_succ'];exact Nat.mul_le_mul_right _ m.short
  exact r'.wide.layer.make m.passage.path m.passage.ok m.passage.phase m.passage.start stop
    m.passage.height (fun _ l r => m.under r' l (by omega))

theorem after (left : 2≤i) (right : i+3≤n) (low : Low b h i lo x) :
    10*(n-u)<10*(i+2)+3*b := by
  have run := m.run r'
  rcases run.after_low r' m.short left right low
      (fun _ l r => m.under r' l (by omega)) with bound|high
  · have lower := Nat.mul_lt_mul_of_pos_left m.low (by decide : 0<10)
    rw [← Nat.mul_assoc] at lower
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le lower bound)
  exact False.elim (Nat.not_le.mpr m.behind (run.rebound m.short (by omega) high))

theorem gap (seen : High b h i lo x c) (pos : 1≤i) (top : i≤n) : i+l≤n := by
  obtain ⟨miss,t,ev⟩ := seen
  have := m.short
  have := ev.clock
  have := ev.value
  have := Nat.mul_le_mul_right (b^h) top
  have bound := Sync.saved r'.wide.layer.base r'.wide.layer.keep
    (by omega : t≤n*b^h) (m.run r').stop (Nat.le_mul_of_pos_left _ pos)
    (Nat.mul_le_mul_right _ (by omega)) (by omega : i*b^(h+1)≤x t+b^(h+1)/4)
    (m.passage.path.restrict ev.ord (Nat.le_refl _))
  have := m.high
  have lim : i*b^(h+1)<(n-l+1)*b^(h+1) := by rw [Nat.succ_mul];omega
  have := Nat.lt_of_mul_lt_mul_right lim
  have := m.digits
  omega
end Middle

end Classification.General.PreFast.FastGraph
