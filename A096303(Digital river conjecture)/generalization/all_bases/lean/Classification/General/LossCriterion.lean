import Classification.General.UnitCriterion
import Classification.General.UnitPropagate

/-! The obstruction only needs to occur at arbitrarily large orders.
A single numerical seed can also be used if all intervening transfer
estimates have been established, including at the starting order. -/
namespace Classification.General.UnitTurn

open Matched

variable {r : Obstruction.Row} {d : Int} {g N n : Nat} {F : Nat → Nat}

theorem from_seed (hr : r ∈ Obstruction.rows) (turn : ∀ k ≥ N, r.groups ∣ r.b^k)
    (steps : ∀ k ≥ N, Transfer r.b d (Group r g) k (F k) (F (k+1)))
    (seed : ∃ p, Group r g p ∧ Reject r.b d p N (F N)) : Losses r d g := by
  have go (n : Nat) (hn : N ≤ n) : ∃ p, Group r g p ∧ Reject r.b d p n (F n) := by
    induction n with
    | zero => rwa [show 0 = N by omega]
    | succ n ih =>
      by_cases entry : n+1 = N
      · rwa [entry]
      obtain ⟨q,group,test⟩ := ih (by omega)
      obtain ⟨p,ok,tag⟩ := rotate_back hr group (turn n (by omega))
      exact ⟨p,ok,(steps n (by omega)).advance test ok tag⟩
  refine ⟨N,?_⟩
  intro k hk
  obtain ⟨p,group,test⟩ := go k hk
  exact ⟨p,group,test.loss (steps k hk).bound⟩

end Classification.General.UnitTurn

namespace Classification.General.Physical.Post

open GroupTiming Launch OrderedCharge.Batch UnitTurn

variable {r : Obstruction.Row} {D : Requests.Data} {b α m e x y : Nat}

def OftenLost (r : Obstruction.Row) (D : Requests.Data) : Prop :=
  ∀ i < r.groups, needed r i = true → postWidth D (next r i) = 3 →
    ∀ N, ∃ n ≥ N, Failed r (D.C-1) (next r i) n

theorem OftenLost.losses (often : OftenLost r D) (mem : (r,D) ∈ rows)
    (peaks : PeakBatch.Peaks r D) (speed : Speeds r D) : WideLosses r D := by
  intro i hi use width
  have hr := row mem
  have hg := next_lt hr i
  have floor := (wide_facts mem hi use width).2.2.2
  obtain ⟨K,H,ctrl⟩ := controls mem peaks speed hg (Int.le_refl _) (floor_bounds mem hg).1
  rw [floor] at ctrl
  exact (cofinal_iff hr (ceiling mem hi use width) ctrl).mp (often i hi use width)

theorem meet_of_often (hb : 11 ≤ b) (upper : b ≤ 127)
    (factor : b-1=2^α*m) (odd : m%2=1) (S : ForBase b Starts)
    (loss : ForBase b OftenLost) (peaks : ForBase b PeakBatch.Peaks)
    (speed : ForBase b Speeds) (hx : Permitted e x) (hy : Permitted e y) :
    Meet b e x y ↔ ∃ n, (x+e)%m = 2^n*(y+e)%m := by
  apply meet_of_losses hb upper factor odd S _ peaks speed hx hy
  intro r D mem eq
  exact (loss r D mem eq).losses mem (peaks r D mem eq) (speed r D mem eq)

end Classification.General.Physical.Post
