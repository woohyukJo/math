import Classification.OctalOne

namespace Classification.Octal.Third
open Ascend Envelope

/-- A clock suffix strictly past its first leading digit has weight
    at least two, until the next power of eight. -/
private theorem weight {k u : Nat} (lo : 8^k<u) (hi : u<8^(k+1)) :
    2≤O.s u := by
  by_cases high : 2*8^k≤u
  · have e : O.s u=O.s (u/8^k)+O.s (u%8^k) := O.splitDigit u k
    have big : 2≤u/8^k := (Nat.le_div_iff_mul_le (O.pow_pos k)).mpr high
    rw [Nat.pow_succ'] at hi
    have small : u/8^k<8 := (Nat.div_lt_iff_lt_mul (O.pow_pos k)).mpr hi
    rw [O.small _ small] at e
    omega
  have e : O.s (1*8^k+(u-8^k))=O.s 1+O.s (u-8^k) :=
    O.prefixSum _ k _ (by change _<8^k;omega)
  rw [Nat.one_mul,Nat.add_sub_of_le (by omega),O.small 1 O.nontriv] at e
  have := O.s_pos (u-8^k) (by omega)
  omega

/-- At every remaining block of length 8^(2p+10) the clock prefix
    pays for the coefficient and the position prefix. Thus the excess
    returns to at most 8^p at the end of each block. -/
theorem floor {m p b r c i x y : Nat} (hm : 19≤m) (hp : 3≤p)
    (size : 7*(m+2)+4≤8^p) (short : 2*p+10<m)
    (hb : b≤4) (hr : r≤7) (hc : c≤4) (eq : c+b=1+r)
    (time : r*8^(m+2)+8^(m+1)+8^(2*p+10)≤i)
    (small : x≤(b+1)*8^(m+1)+8^p) (tag : Tagged 1 c 0 i x)
    (path : Track c 0 i x ((r+1)*8^(m+2)) y) :
    y≤(b+1)*8^(m+1)+8^p := by
  let n := 2*p+10
  have fit : max 19 (n+1)≤m := Nat.max_le.mpr ⟨hm,short⟩
  let k := m+1-n
  let q := r*8^(k+1)+8^k+1
  let z := 7*8^k-2
  let B := (b+1)*8^(m+1)
  have kn : k+n=m+1 := Nat.sub_add_cancel (by have := (Nat.max_le.mp fit).2;omega)
  have kn' : k+1+n=m+2 := by omega
  have pos : 0<8^k := O.pow_pos _
  have start : q*8^n=r*8^(m+2)+8^(m+1)+8^n := by
    unfold q
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc r,← Nat.pow_add,
      ← Nat.pow_add,kn,kn']
  have span : q*8^n+(z+1)*8^n=(r+1)*8^(m+2) := by
    have e : q+(z+1)=(r+1)*8^(k+1) := by
      unfold q z
      rw [Nat.add_mul r,Nat.one_mul,Nat.pow_succ']
      omega
    rw [← Nat.add_mul,e,Nat.mul_assoc,← Nat.pow_add,kn']
  have cost : O.s B=b+1 := by
    have e : O.s (B+0)=O.s (b+1)+O.s 0 := O.prefixSum _ (m+1) _ (O.pow_pos _)
    simpa only [Nat.add_zero,O.s_zero,O.small (b+1) (by change _<8;omega)] using e
  have blocks (t : Nat) (ht : t≤z) :
      Block 1 c 0 (q*8^n+t*8^n) (8^n) (B+t*0) (8^p) (2*8^(p+4)) (8^p) := by
    rw [Nat.mul_zero,Nat.add_zero,← Nat.add_mul]
    have high : r+2≤O.s (q+t) := by
      have endp : 8^k+1+t<8^(k+1) := by
        rw [Nat.pow_succ'];unfold z at ht;omega
      have e : O.s (r*8^(k+1)+(8^k+1+t))=O.s r+O.s (8^k+1+t) :=
        O.prefixSum _ (k+1) _ endp
      rw [show q+t=r*8^(k+1)+(8^k+1+t) by unfold q;omega,e,
        O.small r (by change _<8;omega)]
      exact Nat.add_le_add_left (weight (by omega) endp) _
    apply Envelope.translate (c':=0) (d':=O.s (q+t)-(r+2)) _ _
      (longFloor (a:=1) (.inl rfl) hp (Nat.le_refl n) _)
    · omega
    intro v hv
    have cap : B≤8^(m+2) := by
      unfold B
      rw [show 8^(m+2)=8*8^(m+1) from Nat.pow_succ']
      exact Nat.mul_le_mul_right _ (by omega)
    have : O.s v≤7*(m+2) := O.lowDigits _ _ (Nat.lt_of_lt_of_le hv cap)
    omega
  have joined := concat (R:=0) (by omega) blocks
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at joined
  have initial : q*8^n≤i := by rw [start];exact time
  exact (joined initial (Nat.le_of_eq span.symm) small tag path).2 span.symm

end Classification.Octal.Third
