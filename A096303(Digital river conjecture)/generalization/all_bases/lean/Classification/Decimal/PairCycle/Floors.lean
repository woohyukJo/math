import Classification.Decimal.PairCycle.Peak

namespace Classification.Decimal.PairCycle
open Envelope (Track growth)
variable {a d p n H V : Nat}

private theorem lastDigits {t m k : Nat} (time : t<10^m) (late : 10^m≤t+10^k) :
    9*m≤D.s t+9*k := by
  have e : D.s (10^m-1-t)+D.s t=9*m := D.complement m t time
  have : D.s (10^m-1-t)≤9*k := D.lowDigits k _ (by change _<10^k;omega)
  omega

/-- Raise a smaller floor estimate. The first word is bounded by
    summing worst-case increments. Subsequent words lose at least one
    digit of clock cost to the prefix. -/
theorem floorStep (w : Weak a d) (pos : 1≤n)
    (size : n≤2*p+9) (low : 9*(p+4)≤H) (peakSize : V≤10^(p+4))
    (early : 10^p+(9*(p+4)+1)*10^n<10^(p+4))
    (b : ∀ cost, Weak a cost → Bound a 0 cost (10^n) H V H) :
    Bound a 0 d (10^(2*p+10)) (10^p) (2*10^(p+4)) (10^p) := by
  have cap : ∀ ⦃i j x y⦄, j≤10^(2*p+10) → x≤10^p → Stamp a 0 d i x →
      Track 0 d i x j y → y≤0+2*10^(p+4) := by
    intro i j x y time hx tag path
    have enough : 1<10^(2*p+10-n) := by
      have : 10^1≤10^(2*p+10-n) := D.pow_mono (by omega : 1≤2*p+10-n)
      omega
    have g := suffix (q:=1) (B:=10^(p+4)) (c:=0) (d:=d) pos
      (by omega : n≤2*p+10) enough (by
        intro u hu
        have : D.s u≤9*(p+4) := D.lowDigits _ _ hu
        omega) (by
        intro t ht _
        have := D.s_pos t ht
        rw [show D.s (10^(p+4))=1 from D.powSum _]
        exact ⟨d+(D.s t-1),by omega,w.add _⟩) b
    have start : x≤10^(p+4) := Nat.le_trans hx (D.pow_mono (by omega : p≤p+4))
    have t := peak start time tag path (by
      intro t z r hr
      rw [Nat.one_mul] at hr
      suffices z≤10^p+(9*(p+4)+1)*t by
        have := Nat.mul_le_mul_left (9*(p+4)+1) hr
        omega
      induction r with
      | start => omega
      | @step i v v' past le _ ih =>
        have := ih (by omega)
        have := Nat.mul_le_mul_left (9*(p+4)+1) (by omega : i≤10^n)
        have : D.s v≤9*(p+4) := D.lowDigits _ _ (by change v<10^(p+4);omega)
        rw [Nat.mul_succ];omega) g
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

theorem floors (weakWord : ∀ d, Weak a d → Bound a 0 d 10000 240 1330 240)
    (hp : 3≤p) (d : Nat) (w : Weak a d) :
    Bound a 0 d (10^(2*p+10)) (10^p) (2*10^(p+4)) (10^p) := by
  induction p using Nat.strongRecOn generalizing d with
  | ind p ih =>
    by_cases small : p≤15
    · apply floorStep (n:=4) (H:=240) (V:=1330) w (by omega) (by omega) (by omega) _ _ weakWord
      · have : 10^7≤10^(p+4) := D.pow_mono (by omega : 7≤p+4)
        omega
      rw [Nat.pow_add]
      have big : 10^3≤10^p := D.pow_mono hp
      omega
    let t := (p-7)/3
    have ht : 3≤t ∧ t<p ∧ p≤3*t+9 ∧ 3*t+10≤p+3 := by unfold t;omega
    have budget : 9*(p+4)+1≤10^t := by have := growth t ht.1;omega
    apply floorStep (n:=2*t+10) (H:=10^t) (V:=2*10^(t+4)) w (by omega) (by omega) (by omega)
      (Nat.le_of_lt (D.double (by omega : t+4<p+4))) _ (ih t ht.2.1 ht.1)
    have u := Nat.mul_le_mul_right (10^(2*t+10)) budget
    rw [← Nat.pow_add] at u
    have : 10^(t+(2*t+10))≤10^(p+3) := D.pow_mono (by omega : t+(2*t+10)≤p+3)
    have : 10^p≤10^(p+3) := D.pow_mono (by omega : p≤p+3)
    have : 2*10^(p+3)<10^(p+4) := D.double (by omega : p+3<p+4)
    omega

theorem floorAt (weakWord : ∀ d, Weak a d → Bound a 0 d 10000 240 1330 240)
    (hp : 3≤p) (hn : 2*p+10≤n) (w : Weak a d) :
    Bound a 0 d (10^n) (10^p) (2*10^(p+4)) (10^p) :=
  extendPower (by omega) hn (fun b => floors weakWord hp _ (w.add b))

end Classification.Decimal.PairCycle
