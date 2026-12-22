import Classification.OctalPeak

namespace Classification.Octal.Envelope
variable {a d p n H V : Nat}

theorem lastDigits {t m k : Nat} (time : t<8^m) (late : 8^m≤t+8^k) :
    7*m≤O.s t+7*k := rightWeight late time

theorem growth (p : Nat) (g : 3≤p) : 21*p+110≤8^p := by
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
theorem floorStep (ha : a=1 ∨ a=2)
    (size : n≤2*p+9) (low : 7*(p+4)≤H) (peakSize : V≤8^(p+4))
    (early : 8^p+(7*(p+4)+1)*8^n<8^(p+4))
    (b : ∀ cost, Bound a (a-1) cost (8^n) H V H) :
    Bound a (a-1) d (8^(2*p+10)) (8^p) (2*8^(p+4)) (8^p) := by
  have cap : ∀ ⦃i j x y⦄, j≤8^(2*p+10) → x≤8^p → Tagged a (a-1) d i x →
      Track (a-1) d i x j y → y≤0+2*8^(p+4) := by
    intro i j x y time hx tag path
    have quick : Delay a (a-1) d (8^p) (8^(p+4)) (1*8^n) := by
      apply basicDelay
      rw [Nat.one_mul]
      have := Nat.mul_le_mul_right (8^n) (by omega : 7*(p+4)+(a-1)≤7*(p+4)+1)
      omega
    have charge (t : Nat) (ht : 1≤t) (_ : t<8^(2*p+10-n)) :
        a-1+1≤a-1+d+O.s t := by
      have := O.s_pos t ht;omega
    have enough : 1<8^(2*p+10-n) := by
      have : 8^1≤8^(2*p+10-n) :=
        Nat.pow_le_pow_right (by decide : 0<8) (by omega : 1≤2*p+10-n)
      omega
    have := peak ha (by omega : a-1≤a) (by omega) enough (by omega) low
      quick charge b time hx tag path
    omega
  intro i j x y time hx tag path
  refine ⟨by have := cap time hx tag path;omega,?_⟩
  intro endTime
  subst j
  rw [← Nat.zero_add (8^p)]
  apply drain (B:=0) (W:=8^p) (by omega) cap _ hx tag path
  intro t v z lt late hv _ step
  have g : 2*8^(p+4)<8^(p+5) := O.double (by omega : p+4<p+5)
  have lo := lastDigits lt (by omega : 8^(2*p+10)≤t+8^(p+5))
  have q : v/8^(p+4)≤2 := by
    have e : v/8^(p+4)<3 := (Nat.div_lt_iff_lt_mul
      (show 0<8^(p+4) from O.pow_pos _)).mpr (by have : 0<8^(p+4) := O.pow_pos _;omega)
    omega
  have split : O.s v=O.s (v/8^(p+4))+O.s (v%8^(p+4)) := O.splitDigit v (p+4)
  rw [O.small (v/8^(p+4)) (by change _<8;omega)] at split
  have : O.s (v%8^(p+4))≤7*(p+4) := O.lowDigits _ _ (Nat.mod_lt _ (O.pow_pos _))
  omega

theorem floors (ha : a=1 ∨ a=2) (hp : 3≤p) (d : Nat) :
    Bound a (a-1) d (8^(2*p+10)) (8^p) (2*8^(p+4)) (8^p) := by
  induction p using Nat.strongRecOn generalizing d with
  | ind p ih =>
    by_cases small : p≤15
    · apply floorStep (n:=4) (H:=140) (V:=1206) ha (by omega) (by omega) _ _ (weak ha)
      · have : 8^7≤8^(p+4) := O.pow_mono (by omega : 7≤p+4)
        omega
      rw [Nat.pow_add]
      have big : 8^3≤8^p := O.pow_mono hp
      omega
    let t := (p-7)/3
    have ht : 3≤t ∧ t<p ∧ p≤3*t+9 ∧ 3*t+10≤p+3 := by unfold t;omega
    have budget : 7*(p+4)+1≤8^t := by have := growth t ht.1;omega
    apply floorStep (n:=2*t+10) (H:=8^t) (V:=2*8^(t+4)) ha (by omega) (by omega)
      (Nat.le_of_lt (O.double (by omega : t+4<p+4))) _ (ih t ht.2.1 ht.1)
    have u := Nat.mul_le_mul_right (8^(2*t+10)) budget
    rw [← Nat.pow_add] at u
    have : 8^(t+(2*t+10))≤8^(p+3) := O.pow_mono (by omega : t+(2*t+10)≤p+3)
    have : 8^p≤8^(p+3) := O.pow_mono (by omega : p≤p+3)
    have : 2*8^(p+3)<8^(p+4) := O.double (by omega : p+3<p+4)
    omega

theorem longFloor (ha : a=1 ∨ a=2) (hp : 3≤p) (hn : 2*p+10≤n) (d : Nat) :
    Bound a (a-1) d (8^n) (8^p) (2*8^(p+4)) (8^p) :=
  extendPower hn (floors ha hp)

end Classification.Octal.Envelope
