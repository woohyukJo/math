import Classification.Six.Peak

namespace Classification.Six
variable {a c d r u n m H V : Nat}

def height (r : Nat) := if r≤11 then if r≤4 then 6 else max 7 (r+1) else r+6

theorem heightFit (r : Nat) : 6≤height r ∧ r+1≤height r ∧ height r≤r+6 := by
  unfold height;repeat' first | omega | split

/-- Above the pivot the clock prefix pays for the new digit.
    The last twice-pivot many inputs have a strictly decreasing bound. -/
theorem raiseFloor (kind : Kind a c) (pos : 1≤n)
    (room : 1≤u) (len : n≤2*u) (base : 5*u≤H) (peakSize : V≤6^u)
    (early : 6^r+(5*u+1)*6^n<6^u)
    (prev : ∀ b, Bound a c b (6^n) H V H) :
    Bound a c d (6^(2*u+1)) (6^r) (2*6^u) (6^r) := by
  have hc : c≤1 := by unfold Kind at kind;omega
  have size : 0<6^n := R.pow_pos _
  have arrive : ∀ ⦃i j x y⦄, j≤6^(2*u+1) → x≤6^r → Tagged a c d i x →
      Track c d i x j y → y≤0+2*6^u := by
    intro i j x y time hx tag path
    have enough : 6≤6^(2*u+1-n) := R.pow_mono (by omega : 1≤2*u+1-n)
    have g := suffix (q:=1) (B:=6^u) (c:=c) (d:=d) pos
      (by omega : n≤2*u+1) (by omega) (by
        intro v hv
        have : R.s v≤5*u := R.lowDigits _ _ hv
        omega) (by
        intro t ht _
        have := R.s_pos t ht
        rw [show R.s (6^u)=1 from R.powSum u];omega) prev
    have t := peak (by omega) time tag path (by
      intro t z p ht
      rw [Nat.one_mul] at ht
      have := Nat.mul_le_mul (by omega : 5*u+c≤5*u+1) (by omega : t-i≤6^n)
      exact Nat.le_of_lt (waitBelow (by omega) p)) g
    omega
  intro i j x y time hx tag path
  refine ⟨by have := arrive time hx tag path;omega,?_⟩
  intro endTime
  subst j
  rw [← Nat.zero_add (6^r)]
  apply drain (B:=0) (W:=6^r) (by omega) arrive _ hx tag path
  intro t v z lt late hv _ step
  have high := twoDigits room (by omega : v≤2*6^u)
  have low := twoDigits room (by omega : 6^(2*u+1)-1-t≤2*6^u)
  have e : R.s (6^(2*u+1)-1-t)+R.s t=5*(2*u+1) := R.complement _ _ lt
  omega

theorem floors (kind : Kind a c)
    (word : ∀ b, Bound a c b 1296 (smallFloor a) 276 (smallFloor a))
    (r : Nat) (hr : 2≤r) (d : Nat) :
    Bound a c d (6^(2*height r+1)) (6^r) (2*6^(height r)) (6^r) := by
  induction r using Nat.strongRecOn generalizing d with
  | ind r ih =>
    have fit := heightFit r
    have top : 6^r≤6^(height r-1) := R.pow_mono (by omega : r≤height r-1)
    have mul : 6^(height r)=6*6^(height r-1) := by
      rw [← Nat.pow_succ',show (height r-1).succ=height r by omega]
    intro i j x y clock init tag path
    by_cases small : r≤11
    · have up : height r≤12 := by unfold height;rw [if_pos small];split <;> omega
      have first : 60≤smallFloor a := by unfold smallFloor;split <;> omega
      have large : 6^5≤6^(height r-1) := R.pow_mono (by omega : 5≤height r-1)
      apply raiseFloor (n:=4) (H:=smallFloor a) (V:=276) kind
        (by decide) (by omega) (by omega) (by omega) (by omega) _ word clock init tag path
      by_cases tiny : height r=6
      · have short : r≤4 := by unfold height at tiny;rw [if_pos small] at tiny;split at tiny <;> omega
        have : 6^r≤1296 := R.pow_mono short
        rw [tiny];omega
      have : 6^6≤6^(height r-1) := R.pow_mono (by omega : 6≤height r-1)
      rw [show 6^4=1296 by decide];omega
    have eq : height r=r+6 := by rw [height,if_neg small]
    let t := if r<40 then 4 else r/4
    have data : 2≤t ∧ t<r ∧ t+(2*height t+1)≤height r-1 ∧
        height t+1≤height r ∧ 5*height r+1≤6^t := by
      by_cases short : r<40
      · rw [show t=4 by unfold t;rw [if_pos short],show height 4=6 by decide];omega
      have ht : t=r/4 := by unfold t;rw [if_neg short]
      have := heightFit t
      have : 300*t+600<6^t := Reverse.growth R _ (by omega)
      omega
    apply raiseFloor (n:=2*height t+1) (H:=6^t) (V:=2*6^(height t)) kind
      (by omega) (by omega) (by omega) (by omega) (Nat.le_of_lt (R.double data.2.2.2.1)) _
      (ih t data.2.1 data.1) clock init tag path
    have h := Nat.mul_le_mul_right (6^(2*height t+1)) data.2.2.2.2
    rw [← Nat.pow_add] at h
    have : 6^(t+(2*height t+1))≤6^(height r-1) := R.pow_mono data.2.2.1
    have : 0<6^(height r-1) := R.pow_pos _
    omega

end Classification.Six
