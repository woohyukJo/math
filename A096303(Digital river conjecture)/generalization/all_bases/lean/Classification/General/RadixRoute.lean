import Classification.General.RadixClock

/-! Read the last physical holds backwards, adding each new test at the head of the failure string. Block two needs a hold but contributes no test. A uniqueness estimate is needed only for a string which survives. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

theorem Run.Segment.push (tail : Run.Segment c L G i n) (eq : i=j+1+b^h)
    (large : c.len<2^h) (head : Run.Test c L G (j%c.groups)) :
    Run.Segment c L G j (n+1) := by
  intro t ht
  cases t with
  | zero => exact head
  | succ t =>
    have r := tail t (by omega)
    rw [show i+t=j+t.succ+b^h by omega,← Nat.add_mod_mod _ (b^h),
      Nat.mod_eq_zero_of_dvd (c.factor large),Nat.add_zero] at r
    exact r

structure Route (c : Orbit b) (G : Nat → Nat) (L N e h Y x k : Nat) (A : Int)
    (B : Nat) (miss : Nat → Prop) : Prop where
  permit : Permitted e x
  height : c.len<2^h
  reverse : Reverse.Bounded b (-A) ((b-1)*h+A.natAbs) B
  room : B≤b^h
  reach : ∀ j, 2≤j → j≤N+2 → miss (j-1) → ∃ t, BlockMark b e h Y x A j t
  test : ∀ j, 3≤j → j≤N+2 → miss (j-1) → ∀ z : Site b e h Y x A j,
    Run.Test c L G (z.index k%c.groups)
  recur : ∀ j, 2≤j → j<N+2 → miss (j-1) → ∀ z : Site b e h Y x A j,
    Run.Segment c L G (z.index k) (j-2) → z.Single ∧ B≤z.u ∧ miss j

namespace Route
variable {miss : Nat → Prop}
variable (a : Route c G L N e h Y x k A B miss) (edge : BridgeBoundary b e d0 h Y A)
include a edge

theorem segment (fail : miss 1) (le : n≤N) :
    ∃ z : Site b e h Y x A (n+2), miss (n+1) ∧ Run.Segment c L G (z.index k) n := by
  induction n with
  | zero =>
    obtain ⟨z⟩ := site edge c.base a.permit (a.reach 2 (by omega) (by omega) fail)
    exact ⟨z,fail,by intro t ht;omega⟩
  | succ n ih =>
    obtain ⟨z,m,tail⟩ := ih (by omega)
    obtain ⟨single,high,miss'⟩ := a.recur (n+2) (by omega) (by omega) m z tail
    obtain ⟨p⟩ := site edge c.base a.permit
      (a.reach (n+2+1) (by omega) (by omega) miss')
    have eq := z.next p edge c.base a.reverse a.room high single k
    exact ⟨p,miss',tail.push eq a.height (a.test (n+2+1) (by omega) (by omega) miss' p)⟩

theorem accepted (stop : Run.Blocked c L G N) : ¬miss 1 := by
  intro fail
  obtain ⟨z,_,seg⟩ := a.segment edge fail (Nat.le_refl N)
  exact stop _ seg
end Route

end Classification.General.Radix
