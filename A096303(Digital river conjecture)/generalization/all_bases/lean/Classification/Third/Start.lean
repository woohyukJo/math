import Classification.Third.Prefix

namespace Classification.Octal.Third
open Ascend Envelope

/-- Change the clock origin and the coefficient together. This works
    through the last input before either prefix has a carry. -/
private theorem reclock {B R T c d i j x y : Nat}
    (adjust : ∀ t<T, d+O.s (R+t)=c+O.s (B+t))
    (p : Path c i x j y) (lo : R≤i) (hi : j≤R+T) :
    Path d (B+(i-R)) x (B+(j-R)) y := by
  induction p with
  | refl => exact .refl _ _
  | @step i x z j y e next ih =>
    have := next.order
    have g := adjust (i-R) (by omega)
    rw [Nat.add_sub_of_le lo] at g
    have tail := ih (by omega) hi
    rw [show B+(i+1-R)=B+(i-R)+1 by omega] at tail
    exact .step (by omega) tail

theorem earlyWord {m b r c i x y : Nat}
    (hm : 5≤m) (hb : b≤4) (hr : r≤7) (eq : c+b=1+r)
    (lo : r*8^(m+1)≤i) (tag : Tagged 1 c 0 i x)
    (path : Path c i x (r*8^(m+1)+8^m) y)
    (avoid : ∀ j z, j≤r*8^(m+1)+8^(m+1) → Path c i x j z → z<8^(m+1)) :
    ∃ t, t+r*8^(m+1)=i ∧ Tagged 1 1 0 (b*8^m+t) x ∧
      Path 1 (b*8^m+t) x (b*8^m+8^m) y ∧
      Third.Avoid (b*8^m+8^m) (b*8^m+t) x := by
  let R := r*8^(m+1)
  let B := b*8^m
  let E := 8^(m+1)
  let T := E-B
  have power : E=8*8^m := Nat.pow_succ'
  have big := Nat.mul_le_mul_right (8^m) hb
  have pos : 0<8^m := O.pow_pos _
  have room : B+8^m≤E := by unfold B;omega
  have size : 8^m≤T := by unfold T;omega
  have bound : T≤E := Nat.sub_le _ _
  have origin : O.s R=r := by
    unfold R
    rw [Early.pref,O.small r (by change r<8;omega)]
  have new : O.s B=b := by
    unfold B
    rw [Early.pref,O.small b (by change b<8;omega)]
  have price (t : Nat) (lt : t<T) : 1+O.s (R+t)=c+O.s (B+t) := by
    have right := Speed.prefixDigits (Nat.dvd_mul_left (8^(m+1)) r)
      (Nat.lt_of_lt_of_le lt bound)
    change O.s (R+t)=O.s R+O.s t at right
    have split : T=(8-b%8)*8^m := by
      unfold T B;rw [power,Nat.mod_eq_of_lt (by omega : b<8),Nat.sub_mul]
    have left : O.s (B+t)=O.s b+O.s t :=
      Early.prefixRoom (by rw [← split];exact lt)
    rw [right,left,origin,O.small b (by change b<8;omega)]
    omega
  change R≤i at lo
  have t : Tagged 1 1 0 (B+(i-R)) x := by
    have := residue R
    have := residue B
    have ph : phase 1 0 (B+(i-R)) x=phase c 0 i x := by unfold phase;omega
    unfold Tagged
    rw [ph];exact tag
  have localPath := reclock price path lo (show R+8^m≤R+T by omega)
  change Path 1 _ _ (B+(R+8^m-R)) y at localPath
  rw [Nat.add_sub_cancel_left] at localPath
  refine ⟨i-R,by change i-R+R=i;omega,t,localPath,?_⟩
  intro C div lim j z endTime p
  by_cases small : z<C
  · exact small
  change C≤B+8^m at lim
  have ready : Ready C j z := ⟨div,by omega,.inl endTime⟩
  have base : Case 1 1 := ⟨.inl rfl,.inl rfl⟩
  have ph : allowed 1 1 j z=true :=
    (Ascend.label base).mpr ((fromPath p).tagged t)
  have align : 64 ∣ E := Nat.pow_dvd_pow 8 (by omega : 2≤m+1)
  obtain ⟨k,w,time,high,q⟩ := fromReady base align (by omega) ready ph
  have back (u : Nat) (h : u<T) : c+O.s (B+u)=1+O.s (R+u) := (price u h).symm
  have h := reclock back (p.trans q) (by omega) (by unfold T;omega)
  rw [Nat.add_sub_cancel_left,Nat.add_sub_of_le lo] at h
  have := avoid _ _ (show R+(k-B)≤R+E by omega) h
  exact False.elim (Nat.not_lt_of_ge high this)

end Classification.Octal.Third
