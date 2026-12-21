import Classification.OctalRestartEarly
namespace Classification.Octal.Restart
open Ascend Envelope Speed

variable {m a e i x K : Nat}

theorem shiftedTag (m a i x : Nat) :
    Tagged a (a+1) 0 (8^m+i) x ↔ Tagged a a 0 i x := by
  have := power m
  have g : phase (a+1) 0 (8^m+i) x=phase a 0 i x := by unfold phase;omega
  unfold Tagged;rw [g]

/-- Once the translated height reaches 64 the aligned lower bound
    applies through 7R. -/
def Middle (m a : Nat) := ∀ i x, i≤8^(m+1) → 7*8^m≤x → Tagged a (a+1) 0 i x →
  ∃ j y, j≤8^(m+2) ∧ 8^(m+2)≤y ∧ Path (a+1) i x j y

theorem middleEntry (ha : a=1 ∨ a=2) (hm : 3≤m) (mid : Middle m a)
    (hi : i≤64) (top : 64≤x) (ph : Tagged a a 0 i x) :
    Win (8^(m+2)) a e (8^m+i) (8^(m+2)+x) := by
  have b : Case a a := ⟨ha,.inl rfl⟩
  have big : 512≤8^m := O.pow_mono hm
  have first : Ready 64 i x := ⟨Nat.dvd_refl _,top,.inl hi⟩
  have div : 64 ∣ 7*8^m := Nat.dvd_mul_left_of_dvd
    (Nat.pow_dvd_pow 8 (by omega : 2≤m)) 7
  obtain ⟨j,y,lim,high,path⟩ := fromReady b div (by omega) first ((Ascend.label b).mpr ph)
  have eq : a+O.s (8^m)=(a+1)+O.s 0 := by
    rw [show O.s (8^m)=1 from O.powSum m,O.s_zero]
  have clk (t : Nat) (lt : t<7*8^m) : O.s (8^m+t)=O.s (8^m)+O.s t := by
    have split : O.s t=O.s (t/8^m)+O.s (t%8^m) := O.splitDigit t m
    have q : t/8^m<7 := (Nat.div_lt_iff_lt_mul (O.pow_pos m)).mpr lt
    have low := Nat.mod_lt t (O.pow_pos m)
    have f : O.s ((t/8^m+1)*8^m+t%8^m)=O.s (t/8^m+1)+O.s (t%8^m) :=
      O.prefixSum _ m _ low
    have id : (t/8^m+1)*8^m+t%8^m=8^m+t := by
      rw [Nat.succ_mul,Nat.mul_comm (t/8^m),Nat.add_right_comm,Nat.div_add_mod,Nat.add_comm t]
    rw [id,O.small (t/8^m+1) (by change _<8;omega)] at f
    rw [split,f,O.small (t/8^m) (by change _<8;omega),show O.s (8^m)=1 from O.powSum m]
    omega
  obtain ⟨k,z,hk,hz,t⟩ := translate eq clk (by intro v _;simp only [Nat.zero_add,O.s_zero]) path lim high
  rw [Nat.zero_add] at hz t
  have b' : Case a (a+1) := ⟨ha,.inr rfl⟩
  have phase := t.phase b' ((Ascend.label b').mpr ((shiftedTag m a i x).mpr ph))
  obtain ⟨l,w,stop,g,f⟩ := mid k z (by rw [Nat.pow_succ];omega) hz ((Ascend.label b').mp phase)
  exact finish (t.trans f) stop g

theorem movePath {k z : Nat} (hm : 3≤m) (path : Path a i x k z) (lim : k≤64) :
    Path (a+1) (8^m+i) x (8^m+k) z := by
  have big : 512≤8^m := O.pow_mono hm
  induction path with
  | refl => exact .refl _ _
  | @step l u v k z eq rest ih =>
    have := rest.order
    apply Path.step _ (ih lim)
    change v+O.s (8^m+l)=_
    rw [prefixDigits (Nat.dvd_refl (8^m)) (by omega),show O.s (8^m)=1 from O.powSum m]
    omega

theorem localTrial (ha : a=1 ∨ a=2) (hm : 3≤m) (mid : Middle m a)
    (test : Trial a K i x) (budget : K≤21) (ph : Tagged a a 0 i x) :
    Win (8^(m+2)) a e (8^m+i) (8^(m+2)+x) := by
  have big : 512≤8^m := O.pow_mono hm
  have wide : 8^m≤8^(m+2) := O.pow_mono (by omega : m≤m+2)
  have b : Case a a := ⟨ha,.inl rfl⟩
  have clock (t : Nat) (ht : t<64) : O.s (8^m+t)=1+O.s t := by
    rw [prefixDigits (Nat.dvd_refl (8^m)) (by omega),show O.s (8^m)=1 from O.powSum m]
  induction test with
  | top hi high => exact middleEntry ha hm mid hi high ph
  | @step i x y hi hx eq _ ih =>
    have g := nextPhase b ((Ascend.label b).mpr ph) eq
    apply Win.step _ (ih ((Ascend.label b).mp g))
    rw [aboveStep (by omega)]
    change y+O.s (8^m+i)=_
    rw [clock i hi]
    omega
  | @dip i x r hx eq _ time small cost =>
    let P := 8^(m+2)
    let X := P-1-r
    have neg : X<P := by unfold X P;omega
    have comp : O.s X+O.s r=7*(m+2) :=
      O.complement _ _ (by change r<8^(m+2);omega)
    have up := clock i (by omega)
    have digit := prefixDigits (Nat.dvd_refl P) (show x<P by unfold P;omega)
    rw [show O.s P=1 from O.powSum _] at digit
    have first : Move P a e (8^m+i) (P+x) X := by
      rw [Move,extra,if_neg (by omega),Nat.add_zero (8^m+i),digit,up]
      unfold X P at *;omega
    have clk := clock (i+1) (by omega)
    have low : P+threshold (i+2)+O.s (8^m+i+1)≤X+O.s X+a := by
      rw [Nat.add_assoc (8^m) i 1]
      unfold X P at *;omega
    obtain ⟨Y,next,le⟩ := takeStep (P:=P) (e:=e) low
    let y := Y-P
    have id : Y=P+y := by unfold y;omega
    rw [id] at next
    have tag := (prefixTag (m+2) a (8^m+i) x).mpr ((shiftedTag m a i x).mpr ph)
    have pt := taggedStep next (taggedStep first tag)
    have py := (shiftedTag m a (i+2) y).mp ((prefixTag (m+2) a (8^m+(i+2)) y).mp pt)
    have t := direct b time ((Ascend.label b).mpr py) (by unfold y;omega)
    obtain ⟨k,z,hk,hz,path⟩ := directExit zero t
    rw [Nat.zero_add,Nat.zero_add] at path
    have pz := (Ascend.label b).mp (path.phase b ((Ascend.label b).mpr py))
    apply Win.step first
    apply Win.step next
    apply prepend (movePath hm path (by omega))
    exact middleEntry ha hm mid (by omega) (by omega) pz

end Classification.Octal.Restart
