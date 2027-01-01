import Classification.General.PreGraphProject

/-! Consecutive high cuts give a graph edge. Even a low cut gives a unique continuation as a raw mark, so its predecessor is terminal in the high graph. -/
namespace Classification.General.PreFast.FastGraph
open Matched Chain
open PreTerminal (Mark Seen Event)
variable {b h g k l i j q d n t K L U N W M lo hi u v s H w T Y : Nat}
  {allow : Int → Prop} {p A π : Int} {x y : Nat → Nat} {c a e : Mark}

namespace Run
variable (run : Run b h g L allow lo hi x)
include run

theorem step (pos : 2≤i) (top : i<b) (early : t≤hi) (late : u≤hi)
    (seen : Event (i*b^h) (i*b^(h+1)) lo t x c)
    (low : 8*c.miss≤b^(h+1))
    (event : Event ((i+1)*b^h) ((i+1)*b^(h+1)) lo u x a) :
    edge b h g c a := by
  have hb : 2≤b := by have := run.base;omega
  have sp := Nat.pow_pos (n:=h+1) (by omega : 0<b)
  have clock := seen.clock
  have state := seen.value
  have order := seen.ord
  have time := event.clock
  have val := event.value
  rw [Nat.succ_mul] at time val
  have lt : t≤u := by
    apply Nat.le_of_not_gt; intro bad
    have := seen.below u event.ord bad
    have := event.kind;omega
  have levels (m : Nat) : (i-1)*b^m+b^m=i*b^m := by
    rw [← Nat.succ_mul,show (i-1).succ=i by omega]
  have left : (i-1)*b^h≤t := by
    have prior := run.prefix_bound (q:=i-1)
      (by rw [Nat.sub_add_cancel (by omega : 1≤i)];exact seen) low early (by omega) (by omega)
    exact Nat.le_of_lt prior.1
  have st (j : Nat) (l : t≤j) (r : j≤u) : (i-1)*b^(h+1)≤x j := by
    have := Sync.saved run.base run.keep l (by have := run.stop;omega : j≤b^(h+1))
      (Nat.le_mul_of_pos_left _ (by omega : 0<i)) (Nat.mul_le_mul_right _ (Nat.le_of_lt top))
      (by omega : i*b^(h+1)≤x t+b^(h+1)/4)
      (run.path.restrict order (by omega : j≤hi))
    have := levels (h+1)
    omega
  have moved := PreTerminal.shift hb (run.path.restrict order late) left
    (Nat.le_trans late run.stop) st (fun j l r => by
      rw [Nat.pow_succ' (n:=h+1)]
      exact Nat.lt_of_lt_of_le (event.below j (by omega) r) (Nat.mul_le_mul_right _ top))
  have := levels h
  have := levels (h+1)
  have := st t (Nat.le_refl _) lt
  have := st u lt (Nat.le_refl _)
  refine ⟨_,_,_,⟨by rw [Nat.one_mul];omega,?_⟩,moved,⟨by omega,by omega,?_,event.kind,?_⟩⟩
  · rw [Nat.one_mul,drop_eval _ _ left];omega
  · rw [drop_eval _ _ (Nat.le_trans left lt)];omega
  intro j l r
  have bound := event.below ((i-1)*b^h+j) (by omega) (by omega)
  rw [Nat.succ_mul] at bound
  unfold drop;omega

theorem next (pos : 2≤i) (top : i<b) (cut : (i+1)*b^h≤hi)
    (before : High b h i lo x c) (after : High b h (i+1) lo x a) :
    (transfer b h g L allow).step c a := by
  refine ⟨run.marked cut (by omega) top after,?_⟩
  obtain ⟨small,t,start⟩ := before
  obtain ⟨_,u,event⟩ := after
  have := start.clock
  have := event.clock
  rw [Nat.succ_mul] at cut this
  exact run.step pos top (by omega) (by omega) start small event

theorem terminal (pos : 2≤i) (top : i<b) (cut : (i+1)*b^h≤hi)
    (before : High b h i lo x c) (after : Low b h (i+1) lo x) :
    (transfer b h g L allow).terminal c := by
  obtain ⟨small,t,start⟩ := before
  have := start.clock
  have ord := start.ord
  have past : lo≤(i+1)*b^h := by rw [Nat.succ_mul];omega
  obtain ⟨u,a,_,event⟩ := PreTerminal.first past
    (Nat.le_add_left ((i+1)*b^(h+1)) (x ((i+1)*b^h)))
  have endtime := event.clock
  have later : u≤hi := by omega
  have early : t≤hi := by rw [Nat.succ_mul] at cut;omega
  have trueEdge := run.step pos top early later start small event
  rintro ⟨e,mem,r⟩
  have eq := trueEdge.unique r
  subst e
  exact after ⟨a,mem.2.2.1,u,event⟩
end Run

end Classification.General.PreFast.FastGraph
