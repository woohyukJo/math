import Classification.General.PreFamily
import Classification.General.PreOuterTrace

/-! The price-raised mesh works uniformly on every word index through b. A single next-price stage supplies the reverse estimates at all these prices. -/
namespace Classification.General.PreFast.Sync
open Matched
open Physical.Pre.Outer (Cost)
variable {b g k h n l m i j J V K L d w t lo hi u v R M H s q a T W C e : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f : Nat → Nat → Nat}

def Uniform (b k g : Nat) (allow : Int → Prop) :=
  ∀ r : Nat, 1≤r → r≤b → March.Track b k (g+r) allow

theorem uniform (price : PreTrack.Price b g (g+1))
    (words : PreMesh.Words b g allow) (rot : Rotates (b^(meshExtra b+23)) allow) :
    ∃ K, ∀ k≥K, Uniform b k g allow := by
  have all (j : Nat) : ∃ K, ∀ k≥K, ∀ r≤j, 1≤r → r≤b → March.Track b k (g+r) allow := by
    induction j with
    | zero => exact ⟨0,by intros;omega⟩
    | succ j ih =>
      obtain ⟨N,prior⟩ := ih
      by_cases ok : j+1≤b
      · have raised : PreTrack.Price b g (g+(j+1)) :=
          ⟨price.base,price.low,price.high,by omega,by omega⟩
        obtain ⟨M,next⟩ := March.tracking raised words rot
        refine ⟨N+M,?_⟩
        intro k hk r hr l u
        by_cases e : r=j+1
        · subst r;exact next k (by omega)
        exact prior k (by omega) r (by omega) l u
      exact ⟨N,fun k hk r _ l u => prior k hk r (by omega) l u⟩
  obtain ⟨K,h⟩ := all b
  exact ⟨K,fun k hk r l u => h k hk r u l u⟩

theorem Word.ordinary (w : Word b h d g a L allow x)
    (endAt : hi≤b^(h+1)) (small : ∀ i, lo≤i → i<hi → x i<pivot b h d) :
    ExactPortion b (g+a:Nat) lo hi x := by
  intro i l r
  rw [w.step _ (by omega),update,if_pos (small i l r)]

theorem Word.reach (w : Word b h d g a L allow x) (digit : 1≤d) (top : d<b)
    (st : PreNext.Stage b (g+1) allow T W h) (law : Uniform b h g allow)
    (cost : 1≤a) (limit : a≤b) :
    ∃ t≤(b-d)*b^h+1, pivot b h d≤x t := by
  apply Classical.byContradiction
  intro none
  have stop : (b-d)*b^h+1≤b^(h+1) := by
    have := Nat.mul_le_mul_right (b^h) (by omega : b-d+1≤b)
    rw [Nat.succ_mul] at this
    have := Nat.pow_pos (n:=h) (by omega : 0<b)
    rw [Nat.pow_succ'];omega
  obtain ⟨p,ok,phase⟩ := w.phase
  have run := w.ordinary (lo:=0*b^h) stop (fun i _ h =>
    Nat.lt_of_not_ge (fun bad => none ⟨i,by omega,bad⟩))
  have start : March.Start b h 0 0 x := by
    simp only [March.Start,March.z,Nat.zero_add,Nat.zero_mul];omega
  have rate := law a cost limit
  obtain ⟨t,_,l,hit⟩ := March.reach (i:=0) (j:=b-d) (q:=0) st rate ok
    (by omega) (by omega) (by omega) run (phase.restrict (Nat.zero_le _) stop) start
  exact none ⟨t,l,hit⟩

end Classification.General.PreFast.Sync
