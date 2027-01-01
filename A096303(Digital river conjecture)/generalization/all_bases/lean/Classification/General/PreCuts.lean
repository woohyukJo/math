import Classification.General.PreSample
import Classification.General.PreArrival

/-! The two observations force the clock of a final hold into the
strict interior. Both estimates are on the one positive portion
immediately preceding that hold. -/
namespace Classification.General.Physical.Pre
open Matched

variable {b g k J T lo q S τ w j : Nat} {a d p : Int} {x : Nat → Nat}
    {allow : Int → Prop}

theorem observation (hb : 128 ≤ b) (rot : Rotates (b^(k+1)) allow)
    (reach : PortionHit b a (b^(k+2)) lo (T+1) x τ w)
    (ok : allow p) (phase : PortionPhase b a lo (T+1) x p)
    (fit : q < b) (cost : (J:Int) ≤ (g:Int)-(a-q))
    (safe : PreObserve.Safe b g d (a-q) allow k)
    (left : q*b^(k+1) ≤ S) (middle : S ≤ T) (right : T < (q+1)*b^(k+1))
    (test : T ≤ q*b^(k+1)+((a-q-d).toNat+1)*b^k ∨
      (q+1)*b^(k+1) ≤ S+b^k)
    (bound : 10*x (max lo S) ≤ allowance b J k) : False := by
  have base : 2 ≤ b := by omega
  let v := max lo S
  have live := reach.nonempty
  have endTime := reach.clock
  have start : q*b^(k+1) ≤ v := by unfold v; omega
  have sub : lo ≤ v := Nat.le_max_left _ _
  have order : v ≤ T+1 := by unfold v; omega
  have full : T+1 ≤ b^(k+2) := by omega
  have seg : ExactPortion b a v (T+1) x := reach.portion.restrict sub (Nat.le_refl _)
  have run := drop_top (q:=q) base (by omega : 1 ≤ k+2) seg start full
  have tag := drop_top_phase base (by omega : 1 ≤ k+2) fit seg
    (phase.restrict sub (Nat.le_refl _)) order start full
  simp only [show k+2-1=k+1 by omega] at run tag
  have group := rot (q*b^(k+1)) (Nat.dvd_mul_left _ _) _ ok
  have init : 10*drop (q*b^(k+1)) 0 x (v-q*b^(k+1)) ≤ (10*(J+2)+3*b)*b^(k+1) := by
    rw [drop_eval _ _ start,Nat.sub_zero]
    exact bound
  rw [Nat.succ_mul q] at right test
  have under := safe cost (Nat.sub_le_sub_right order _) (by omega)
    (by have hv : S ≤ v := Nat.le_max_right _ _; omega) init run group tag
  rw [drop_eval _ _ (by omega),Nat.sub_zero,reach.hit] at under
  omega

theorem two_cuts (hb : 128 ≤ b) (rot : Rotates (b^(k+1)) allow)
    (short : ShortStart b g allow k) (ends : Ends b g allow k)
    (room : 20*(b*(k+2)) ≤ b^(k+1)) (cost : a.toNat ≤ k+2)
    (reach : PortionHit b a (b^(k+2)) lo (T+1) x τ w)
    (ok : allow p) (phase : PortionPhase b a lo (T+1) x p)
    (init : lo=0 ∨ x lo ≤ b*(k+2))
    (start : 2 ≤ q) (fit : q < b)
    (left : q*b^(k+1) ≤ T) (right : T < (q+1)*b^(k+1))
    (minPrice : d ≤ a-q) (space : a-q+6 ≤ g)
    (width : (g:Int)-(a-q) < b)
    (safe : PreObserve.Safe b g d (a-q) allow k) :
    q*b^(k+1)+lag b (k+2) d (a-q) < T ∧ T+b^k < (q+1)*b^(k+1) := by
  let J := ((g:Int)-(a-q)).toNat
  have price : (J:Int) = (g:Int)-(a-q) := by unfold J; omega
  have first : q*b^(k+1) = (q-1)*b^(k+1)+b*b^k := by
    rw [← Nat.pow_succ',← Nat.succ_mul,show (q-1).succ=q by omega]
  constructor
  · apply Nat.lt_of_not_ge
    intro late
    have bound := sample (J:=J-1) (s:=q-1) (n:=b) hb rot short ends room cost reach ok phase init
      (by omega) (by omega) (by omega) (by omega) (by omega) (.inl rfl) first (by omega)
    apply observation hb rot reach ok phase fit (by omega : (↑(J-1 : Nat):Int) ≤ ↑g-(a-q))
      safe (Nat.le_refl _) left right _ bound
    left
    rw [lag,show (a-q-d+1).toNat = (a-q-d).toNat+1 by omega] at late
    exact late
  apply Nat.lt_of_not_ge
  intro late
  let S := q*b^(k+1)+(b-1)*b^k
  have endAt : (q+1)*b^(k+1) = S+b^k := by
    unfold S
    rw [Nat.succ_mul q, Nat.add_assoc, ← Nat.succ_mul (b-1),show (b-1).succ=b by omega,
      ← Nat.pow_succ' (n:=k)]
  have past : S ≤ T := by omega
  have lb : q*b^(k+1) ≤ S := Nat.le_add_right _ _
  have bound := sample (J:=J) (T:=S) (n:=b-1) hb rot short ends room cost reach ok phase init
    (by omega) fit (by omega) (by omega) (by omega) (.inr rfl) rfl (by omega)
  exact observation hb rot reach ok phase fit (by omega : (J:Int) ≤ ↑g-(a-q)) safe lb past right
    (.inr (Nat.le_of_eq endAt)) bound

end Classification.General.Physical.Pre
