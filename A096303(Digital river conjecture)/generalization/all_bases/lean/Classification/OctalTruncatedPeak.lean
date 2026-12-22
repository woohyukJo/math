import Classification.OctalGridBounds

namespace Classification.Octal.Envelope

/-- After the last five-place prefix of weight two, the clock
    contributes at least three throughout each remaining subword. -/
private theorem prefixThree {t : Nat} (lo : 2*8^4+1≤t) (hi : t<8^5) :
    3≤O.s t := by
  have e : O.s t=O.s (t/4096)+O.s (t%4096) := O.splitDigit t 4
  rw [O.small (t/4096) (by change _<8;omega)] at e
  by_cases eq : t/4096=2
  · have := O.s_pos (t%4096) (by omega);omega
  omega

/-- The clock length 8^(n+5) can be shorter than the position
    threshold 8^k. After the delay the excess has coefficient at
    most one and is controlled by the long-word floor bound. -/
private theorem delayedPeak {k H n : Nat} (hk : 74≤k) (len : k-6≤n)
    (start : H≤8^k) (wait : Delay 2 3 0 H (8^k) ((2*8^4+1)*8^n)) :
    Bound 2 3 0 (8^(n+5)) H (8^k+8^(k-20)) (8^k+8^(k-20)) := by
  let p := (k-18)/2
  let q := 2*8^4+1
  let z := 8^5-q-1
  have size : 3≤p ∧ 2*p+10≤n ∧ k≤2*p+19 ∧ p+4<k-20 := by unfold p;omega
  have cap : 7*k≤8^p := by have := growth p size.1;omega
  have peakSize : 2*8^(p+4)<8^(k-20) := O.double size.2.2.2
  have span : q*8^n+(z+1)*8^n=8^(n+5) := by
    rw [← Nat.add_mul,show q+(z+1)=8^5 by decide,← Nat.pow_add,Nat.add_comm 5]
  have blocks (t : Nat) (ht : t≤z) :
      Block 2 3 0 (q*8^n+t*8^n) (8^n) (8^k+t*0) (8^p) (2*8^(p+4)) (8^p) := by
    rw [Nat.mul_zero,Nat.add_zero,← Nat.add_mul]
    have high := prefixThree (show 2*8^4+1≤q+t by unfold q;omega)
      (by unfold z q at *;omega)
    apply translate (c':=1) (d':=O.s (q+t)-3) _ _
      (longFloor (a:=2) (.inr rfl) size.1 size.2.1 _)
    · rw [show O.s (8^k)=1 from O.powSum k];omega
    intro v hv
    have : O.s v≤7*k := O.lowDigits k _ hv
    omega
  have joined := concat (R:=0) (by omega) blocks
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at joined
  intro i j x y time small tag path
  suffices b : y≤8^k+8^(k-20) from ⟨b,fun _ => b⟩
  by_cases late : q*8^n≤i
  · have b := (joined late (by omega) (by omega) tag path).1
    omega
  by_cases early : j≤q*8^n
  · have := wait early small tag path;omega
  obtain ⟨v,l,u⟩ := path.cutAt (by omega : i≤q*8^n) (by omega)
  have lim := wait (Nat.le_refl _) small tag l
  have b := (joined (Nat.le_refl _) (by omega) (by omega) (l.tagged tag) u).1
  omega

theorem shortPeak {k H : Nat} (hk : 74≤k) (start : H≤8^k)
    (wait : Delay 2 3 0 H (8^k) ((2*8^4+1)*8^(k-6))) :
    Bound 2 3 0 (8^(k-1)) H (8^k+8^(k-20)) (8^k+8^(k-20)) := by
  rw [show k-1=k-6+5 by omega]
  exact delayedPeak hk (Nat.le_refl _) start wait

theorem nextPeak {k H : Nat} (hk : 74≤k) (start : H≤8^k)
    (wait : Delay 2 3 0 H (8^k) ((2*8^4+1)*8^(k-5))) :
    Bound 2 3 0 (8^k) H (8^k+8^(k-20)) (8^k+8^(k-20)) := by
  have h : Bound 2 3 0 (8^(k-5+5)) H (8^k+8^(k-20)) (8^k+8^(k-20)) :=
    delayedPeak hk (by omega) start wait
  rw [Nat.sub_add_cancel (show 5≤k by omega)] at h
  intro i j x y lim small tag path
  exact h lim small tag path

end Classification.Octal.Envelope
