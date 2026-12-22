import Classification.Decimal.Gate.Early
import Classification.Decimal.Gate.Burst
namespace Classification.Decimal.Restart
open Ascend Envelope Speed

variable {m a e i x K : Nat}

theorem tagIff {c j y : Nat} : allowed c j y=true ↔ Tagged c 0 j y := by
  simp only [allowed,decide_eq_true_eq,Tagged,phase]
  omega

theorem shiftedTag (m a i x : Nat) :
    Tagged (a+1) 0 (10^m+i) x ↔ Tagged a 0 i x := by
  have := power m
  have g : phase (a+1) 0 (10^m+i) x=phase a 0 i x := by unfold phase;omega
  unfold Tagged;rw [g]

/-- Once the translated height reaches 100 the aligned lower bound
    applies through 9R. -/
def Middle (m a : Nat) := ∀ i x, i≤10^(m+1) → 9*10^m≤x → Tagged (a+1) 0 i x →
  ∃ j y, j≤10^(m+2) ∧ 10^(m+2)≤y ∧ Path (a+1) i x j y

theorem middleEntry (ha : 2≤a ∧ a≤5) (hm : 3≤m) (mid : Middle m a)
    (hi : i≤100) (top : 100≤x) (ph : Tagged a 0 i x) :
    Win (10^(m+2)) a e (10^m+i) (10^(m+2)+x) := by
  have b := ha
  have big : 1000≤10^m := D.pow_mono hm
  have first : Ready 100 i x := ⟨Nat.dvd_refl _,top,.inl hi⟩
  have div : 100 ∣ 9*10^m := Nat.dvd_mul_left_of_dvd
    (Nat.pow_dvd_pow 10 (by omega : 2≤m)) 9
  obtain ⟨j,y,lim,high,path⟩ := fromReady b div (by omega) first (tagIff.mpr ph)
  have eq : a+D.s (10^m)=(a+1)+D.s 0 := by
    rw [show D.s (10^m)=1 from D.powSum m,D.s_zero]
  have clk (t : Nat) (lt : t<9*10^m) : D.s (10^m+t)=D.s (10^m)+D.s t := by
    have split : D.s t=D.s (t/10^m)+D.s (t%10^m) := D.splitDigit t m
    have q : t/10^m<9 := (Nat.div_lt_iff_lt_mul (D.pow_pos m)).mpr lt
    have low := Nat.mod_lt t (D.pow_pos m)
    have f : D.s ((t/10^m+1)*10^m+t%10^m)=D.s (t/10^m+1)+D.s (t%10^m) :=
      D.prefixSum _ m _ low
    have id : (t/10^m+1)*10^m+t%10^m=10^m+t := by
      rw [Nat.succ_mul,Nat.mul_comm (t/10^m),Nat.add_right_comm,Nat.div_add_mod,Nat.add_comm t]
    rw [id,D.small (t/10^m+1) (by change _<10;omega)] at f
    rw [split,f,D.small (t/10^m) (by change _<10;omega),show D.s (10^m)=1 from D.powSum m]
    omega
  obtain ⟨k,z,hk,hz,t⟩ := translate eq clk (by intro v _;simp only [Nat.zero_add,D.s_zero]) path lim high
  rw [Nat.zero_add] at hz t
  have phase := t.phase (tagIff.mpr ((shiftedTag m a i x).mpr ph))
  obtain ⟨l,w,stop,g,f⟩ := mid k z (by rw [Nat.pow_succ];omega) hz (tagIff.mp phase)
  exact finish (t.trans f) stop g

theorem movePath {k z : Nat} (hm : 3≤m) (path : Path a i x k z) (lim : k≤100) :
    Path (a+1) (10^m+i) x (10^m+k) z := by
  have big : 1000≤10^m := D.pow_mono hm
  induction path with
  | refl => exact .refl _ _
  | @step l u v k z eq rest ih =>
    have := rest.order
    apply Path.step _ (ih lim)
    change v+D.s (10^m+l)=_
    rw [prefixDigits (Nat.dvd_refl (10^m)) (by omega),show D.s (10^m)=1 from D.powSum m]
    omega

theorem localTrial (ha : 2≤a ∧ a≤5) (hm : 3≤m) (mid : Middle m a)
    (test : Trial a K i x) (budget : K≤36) (ph : Tagged a 0 i x) :
    Win (10^(m+2)) a e (10^m+i) (10^(m+2)+x) := by
  have big : 1000≤10^m := D.pow_mono hm
  have wide : 10^m≤10^(m+2) := D.pow_mono (by omega : m≤m+2)
  have b := ha
  have clock (t : Nat) (ht : t<100) : D.s (10^m+t)=1+D.s t := by
    rw [prefixDigits (Nat.dvd_refl (10^m)) (by omega),show D.s (10^m)=1 from D.powSum m]
  induction test with
  | top hi high => exact middleEntry ha hm mid hi high ph
  | @step i x y hi hx eq _ ih =>
    have g := nextPhase (tagIff.mpr ph) eq
    apply Win.step _ (ih (tagIff.mp g))
    rw [aboveStep (by omega)]
    change y+D.s (10^m+i)=_
    rw [clock i hi]
    omega
  | @dip i x r hx eq _ time small cost =>
    let P := 10^(m+2)
    let X := P-1-r
    have neg : X<P := by unfold X P;omega
    have comp : D.s X+D.s r=9*(m+2) :=
      D.complement _ _ (by change r<10^(m+2);omega)
    have up := clock i (by omega)
    have digit := prefixDigits (Nat.dvd_refl P) (show x<P by unfold P;omega)
    rw [show D.s P=1 from D.powSum _] at digit
    have first : Move P a e (10^m+i) (P+x) X := by
      rw [Move,extra,if_neg (by omega),Nat.add_zero (10^m+i),digit,up]
      unfold X P at *;omega
    have clk := clock (i+1) (by omega)
    have low : P+threshold (i+2)+D.s (10^m+i+1)≤X+D.s X+a := by
      rw [Nat.add_assoc (10^m) i 1]
      unfold X P at *;omega
    obtain ⟨Y,next,le⟩ := takeStep (P:=P) (e:=e) low
    let y := Y-P
    have id : Y=P+y := by unfold y;omega
    rw [id] at next
    have tag := (prefixTag (m+2) a (10^m+i) x).mpr ((shiftedTag m a i x).mpr ph)
    have pt := taggedStep next (taggedStep first tag)
    have py := (shiftedTag m a (i+2) y).mp ((prefixTag (m+2) a (10^m+(i+2)) y).mp pt)
    have t := direct b time (tagIff.mpr py) (by unfold y;omega)
    obtain ⟨k,z,hk,hz,path⟩ := directExit zero t
    rw [Nat.zero_add,Nat.zero_add] at path
    have pz := tagIff.mp (path.phase (tagIff.mpr py))
    apply Win.step first
    apply Win.step next
    apply prepend (movePath hm path (by omega))
    exact middleEntry ha hm mid (by omega) (by omega) pz

end Classification.Decimal.Restart
