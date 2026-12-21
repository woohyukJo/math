import Classification.Decimal.Peak

namespace Classification.Decimal.Envelope
variable {d p n H V : Nat}

private theorem lastDigits {t m k : Nat} (time : t<10^m) (late : 10^m≤t+10^k) :
    9*m≤D.s t+9*k := by
  have e : D.s (10^m-1-t)+D.s t=9*m := D.complement m t time
  have : D.s (10^m-1-t)≤9*k := D.lowDigits k _ (by change _<10^k;omega)
  omega

theorem growth (p : Nat) (g : 3≤p) : 27*p+130≤10^p := by
  induction p with
  | zero => omega
  | succ p ih =>
    by_cases h : 3≤p
    · have := ih h
      rw [Nat.pow_succ];omega
    rw [show p=2 by omega];decide

/-- Raise a smaller floor estimate. The first word is bounded by
    summing worst-case increments. Subsequent words lose at least one
    digit of clock cost to the prefix. -/
theorem floorStep
    (size : n≤2*p+9) (low : 9*(p+4)≤H) (peakSize : V≤10^(p+4))
    (early : 10^p+(9*(p+4)+1)*10^n<10^(p+4))
    (b : ∀ cost, Bound 1 cost (10^n) H V H) :
    Bound 1 d (10^(2*p+10)) (10^p) (2*10^(p+4)) (10^p) := by
  have cap : ∀ ⦃i j x y⦄, j≤10^(2*p+10) → x≤10^p → Tagged 1 d i x →
      Track 1 d i x j y → y≤0+2*10^(p+4) := by
    intro i j x y time hx tag path
    have quick : Delay 1 d (10^p) (10^(p+4)) (1*10^n) := by
      apply basicDelay
      rw [Nat.one_mul]
      exact early
    have charge (t : Nat) (ht : 1≤t) (_ : t<10^(2*p+10-n)) :
        1+1≤1+d+D.s t := by
      have := D.s_pos t ht;omega
    have enough : 1<10^(2*p+10-n) := by
      have : 10^1≤10^(2*p+10-n) :=
        Nat.pow_le_pow_right (by decide : 0<10) (by omega : 1≤2*p+10-n)
      omega
    have := peak (by decide : 1≤2) (by omega) enough (by omega) low
      quick charge b time hx tag path
    omega
  intro i j x y time hx tag path
  refine ⟨by have := cap time hx tag path;omega,?_⟩
  intro endTime
  subst j
  rw [← Nat.zero_add (10^p)]
  apply drain (B:=0) (W:=10^p) (by omega) cap _ hx tag path
  intro t v z lt late hv _ step
  have g : 2*10^(p+4)<10^(p+5) := D.double (by omega : p+4<p+5)
  have lo := lastDigits lt (by omega : 10^(2*p+10)≤t+10^(p+5))
  have q : v/10^(p+4)≤2 := by
    have e : v/10^(p+4)<3 := (Nat.div_lt_iff_lt_mul
      (show 0<10^(p+4) from D.pow_pos _)).mpr (by have : 0<10^(p+4) := D.pow_pos _;omega)
    omega
  have split : D.s v=D.s (v/10^(p+4))+D.s (v%10^(p+4)) := D.splitDigit v (p+4)
  rw [D.small (v/10^(p+4)) (by change _<10;omega)] at split
  have : D.s (v%10^(p+4))≤9*(p+4) := D.lowDigits _ _ (Nat.mod_lt _ (D.pow_pos _))
  omega

theorem floors (weakWord : ∀ d, Bound 1 d 10000 240 1330 240) (hp : 3≤p) (d : Nat) :
    Bound 1 d (10^(2*p+10)) (10^p) (2*10^(p+4)) (10^p) := by
  induction p using Nat.strongRecOn generalizing d with
  | ind p ih =>
    by_cases small : p≤15
    · apply floorStep (n:=4) (H:=240) (V:=1330) (by omega) (by omega) _ _ weakWord
      · have : 10^7≤10^(p+4) := D.pow_mono (by omega : 7≤p+4)
        omega
      rw [Nat.pow_add]
      have big : 10^3≤10^p := D.pow_mono hp
      omega
    let t := (p-7)/3
    have ht : 3≤t ∧ t<p ∧ p≤3*t+9 ∧ 3*t+10≤p+3 := by unfold t;omega
    have budget : 9*(p+4)+1≤10^t := by have := growth t ht.1;omega
    apply floorStep (n:=2*t+10) (H:=10^t) (V:=2*10^(t+4)) (by omega) (by omega)
      (Nat.le_of_lt (D.double (by omega : t+4<p+4))) _ (ih t ht.2.1 ht.1)
    have u := Nat.mul_le_mul_right (10^(2*t+10)) budget
    rw [← Nat.pow_add] at u
    have : 10^(t+(2*t+10))≤10^(p+3) := D.pow_mono (by omega : t+(2*t+10)≤p+3)
    have : 10^p≤10^(p+3) := D.pow_mono (by omega : p≤p+3)
    have : 2*10^(p+3)<10^(p+4) := D.double (by omega : p+3<p+4)
    omega

theorem longFloor (weakWord : ∀ d, Bound 1 d 10000 240 1330 240) (hp : 3≤p) (hn : 2*p+10≤n) (d : Nat) :
    Bound 1 d (10^n) (10^p) (2*10^(p+4)) (10^p) :=
  extendPower hn (floors weakWord hp)

end Classification.Decimal.Envelope
