import Classification.General.PreNearbyPull

/-!
Finite clock changes for the simultaneous prefix assertion. The
clock-one and clock-two inputs have the same normalized parameter.
On removing the prefix, the map on offsets is v ↦ F(v)+a+m-s(t).
-/
namespace Classification.General.PreNearby
open HeightRows PreUnitLift

def AtClock (b : Nat) (a p : Int) (m t C v : Nat) :=
  Chart.Normal b (a+m) ⟨t,v⟩ p →
    ∀ n, C*(v+1) ≤ b^n → SuccessAt b a t (m*b^n+v)

def TypicalAt (b : Nat) (a p : Int) (m t : Nat) :=
  ∃ C, Negligible b fun v => ¬ AtClock b a p m t C v

variable {b t m v w n C : Nat} {a p : Int}

theorem one (hb : 2 ≤ b) (hm : m < b) (low : v < b^n)
    (step : (w:Int) = Chart.positive b (a+m) t v)
    (success : SuccessAt b a (t+1) (m*b^n+w)) :
    SuccessAt b a t (m*b^n+v) := by
  let f (j : Nat) := if j=t then m*b^n+v else m*b^n+w
  have first : f t=m*b^n+v := if_pos rfl
  have next : f (t+1)=m*b^n+w := if_neg (by omega)
  have path : ExactPortion b a t (t+1) f := by
    intro j l u
    rw [show j=t by omega,next,first,Chart.positive,digits_prefix hb _ _ _ low,digits_small hb _ hm]
    unfold Chart.positive at step
    omega
  rw [← next] at success
  rw [← first]
  exact pull hb (Nat.le_succ _) path success

theorem earlier (hb : 2 ≤ b) (hm : m < b) (large : (a+m-↑(digits b t)).natAbs ≤ v)
    (next : AtClock b a p m (t+1) C (move b (a+m-↑(digits b t)) v)) :
    AtClock b a p m t (C*(2+(a+m-↑(digits b t)).natAbs)+1) v := by
  let d := a+m-↑(digits b t)
  let w := move b d v
  have fee : -d ≤ ↑d.natAbs := by simpa using Int.le_natAbs (a:=-d)
  have fee' := Int.le_natAbs (a:=d)
  change d.natAbs ≤ v at large
  have step : (w:Int)=Chart.positive b (a+m) t v := by
    unfold w move Chart.positive
    have : d = a+m-↑(digits b t) := rfl
    omega
  have fit : w+1 ≤ (2+d.natAbs)*(v+1) := by
    have := digits_le_value hb v
    rw [Nat.mul_succ,Nat.add_mul]
    unfold w move
    omega
  intro tag n cut
  have label := LowerWord.positive_next hb tag (Int.ofNat_nonneg _)
    (y:=↑w) (by rw [Int.toNat_ofNat]; exact step)
  change (C*(2+d.natAbs)+1)*(v+1) ≤ b^n at cut
  rw [Nat.succ_mul,Nat.mul_assoc] at cut
  have allowance := Nat.mul_le_mul_left C fit
  exact one hb hm (by omega) step (next label n (by change C*(w+1) ≤ b^n; omega))

theorem TypicalAt.previous (hb : 2 ≤ b) (hm : m < b) (next : TypicalAt b a p m (t+1)) :
    TypicalAt b a p m t := by
  obtain ⟨C,small⟩ := next
  let d := a+m-↑(digits b t)
  refine ⟨C*(2+d.natAbs)+1,subset (union (bounded b d.natAbs) (pullback hb d small)) ?_⟩
  intro v fails
  by_cases short : v < d.natAbs
  · exact Or.inl short
  exact Or.inr fun good => fails (earlier hb hm (Nat.le_of_not_gt short) good)

theorem TypicalAt.tagged (hb : 2 ≤ b) (hm : m < b) (typical : TypicalAt b a p m t) :
    ∃ C, Negligible b fun v => ¬ Tagged b a p m C v := by
  induction t with
  | zero => exact typical
  | succ t ih => exact ih (typical.previous hb hm)

end Classification.General.PreNearby
