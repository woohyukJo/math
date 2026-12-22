import Classification.Seven.Peak

namespace Classification.Seven
variable {c d r u n m H V : Nat}

def height (r : Nat) := if r≤11 then if r≤4 then 6 else max 7 (r+1) else r+6

theorem heightFit (r : Nat) : 6≤height r ∧ r+1≤height r ∧ height r≤r+6 := by
  unfold height;repeat' first | omega | split

/-- Above the pivot the clock prefix pays for the new digit.
    The last twice-pivot many inputs have a strictly decreasing bound. -/
theorem raiseFloor (hc : c≤1) (pos : 1≤n)
    (room : 1≤u) (len : n≤2*u) (base : 6*u≤H) (peakSize : V≤7^u)
    (early : 7^r+(6*u+1)*7^n<7^u)
    (prev : ∀ b, Bound c b (7^n) H V H) :
    Bound c d (7^(2*u+1)) (7^r) (2*7^u) (7^r) := by
  have size : 0<7^n := R.pow_pos _
  have arrive : ∀ ⦃i j x y⦄, j≤7^(2*u+1) → x≤7^r → Tagged c d i x →
      Track c d i x j y → y≤0+2*7^u := by
    intro i j x y time hx tag path
    have enough : 7≤7^(2*u+1-n) := R.pow_mono (by omega : 1≤2*u+1-n)
    have g := suffix (q:=1) (B:=7^u) (c:=c) (d:=d) pos
      (by omega : n≤2*u+1) (by omega) (by
        intro v hv
        have : R.s v≤6*u := R.lowDigits _ _ hv
        omega) (by
        intro t ht _
        have := R.s_pos t ht
        rw [show R.s (7^u)=1 from R.powSum u];omega) prev
    have t := peak (by omega) time tag path (by
      intro t z p ht
      rw [Nat.one_mul] at ht
      have := Nat.mul_le_mul (by omega : 6*u+c≤6*u+1) (by omega : t-i≤7^n)
      exact Nat.le_of_lt (waitBelow (by omega) p)) g
    omega
  intro i j x y time hx tag path
  refine ⟨by have := arrive time hx tag path;omega,?_⟩
  intro endTime
  subst j
  rw [← Nat.zero_add (7^r)]
  apply drain (B:=0) (W:=7^r) (by omega) arrive _ hx tag path
  intro t v z lt late hv _ step
  have high := twoDigits room (by omega : v≤2*7^u)
  have low := twoDigits room (by omega : 7^(2*u+1)-1-t≤2*7^u)
  have e : R.s (7^(2*u+1)-1-t)+R.s t=6*(2*u+1) := R.complement _ _ lt
  omega

theorem floors (hc : c≤1)
    (word : ∀ b, Bound c b 2401 (120) 411 (120))
    (r : Nat) (hr : 2≤r) (d : Nat) :
    Bound c d (7^(2*height r+1)) (7^r) (2*7^(height r)) (7^r) := by
  induction r using Nat.strongRecOn generalizing d with
  | ind r ih =>
    have fit := heightFit r
    have top : 7^r≤7^(height r-1) := R.pow_mono (by omega : r≤height r-1)
    have mul : 7^(height r)=7*7^(height r-1) := by
      rw [← Nat.pow_succ',show (height r-1).succ=height r by omega]
    intro i j x y clock init tag path
    by_cases small : r≤11
    · have up : height r≤12 := by unfold height;rw [if_pos small];split <;> omega
      have large : 7^5≤7^(height r-1) := R.pow_mono (by omega : 5≤height r-1)
      apply raiseFloor (n:=4) (H:=120) (V:=411) hc
        (by decide) (by omega) (by omega) (by omega) (by omega) _ word clock init tag path
      by_cases tiny : height r=6
      · have short : r≤4 := by unfold height at tiny;rw [if_pos small] at tiny;split at tiny <;> omega
        have : 7^r≤2401 := R.pow_mono short
        rw [tiny];omega
      have : 7^6≤7^(height r-1) := R.pow_mono (by omega : 6≤height r-1)
      rw [show 7^4=2401 by decide];omega
    have eq : height r=r+6 := by rw [height,if_neg small]
    let t := if r<40 then 4 else r/4
    have data : 2≤t ∧ t<r ∧ t+(2*height t+1)≤height r-1 ∧
        height t+1≤height r ∧ 6*height r+1≤7^t := by
      by_cases short : r<40
      · rw [show t=4 by unfold t;rw [if_pos short],show height 4=6 by decide];omega
      have ht : t=r/4 := by unfold t;rw [if_neg short]
      have := heightFit t
      have : 300*t+600<7^t := Reverse.growth R _ (by omega)
      omega
    apply raiseFloor (n:=2*height t+1) (H:=7^t) (V:=2*7^(height t)) hc
      (by omega) (by omega) (by omega) (by omega) (Nat.le_of_lt (R.double data.2.2.2.1)) _
      (ih t data.2.1 data.1) clock init tag path
    have h := Nat.mul_le_mul_right (7^(2*height t+1)) data.2.2.2.2
    rw [← Nat.pow_add] at h
    have : 7^(t+(2*height t+1))≤7^(height r-1) := R.pow_mono data.2.2.1
    have : 0<7^(height r-1) := R.pow_pos _
    omega

end Classification.Seven
