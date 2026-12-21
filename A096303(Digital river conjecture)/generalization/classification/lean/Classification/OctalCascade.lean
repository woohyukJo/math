import Classification.OctalWordBound

namespace Classification.Octal.Envelope

variable {a h k i x M A : Nat}

def DelayLaw (a : Nat) := ∀ k≥10, Waiting a k (8^(k-7))

theorem seven (ha : a=1 ∨ a=2) (law : DelayLaw a)
    (hk : 10≤k) (kh : k<h) :
    let J := 8^h-8^(k+1)
    Block a a 0 J (7*8^k) J (8^(k-7)) (6*8^k+(2*8^k-8193)) (6*8^k+(8^k+7*k)) := by
  intro J
  have s : 7*k+8≤8^(k-7) := by
    have := growth (k-7) (by omega)
    omega
  have align : 8^k ∣ J := Nat.dvd_sub (Nat.pow_dvd_pow 8 (Nat.le_of_lt kh))
    (Nat.pow_dvd_pow 8 (by omega))
  have size : 8^(k+1)≤8^h := O.pow_mono kh
  apply concat (n:=6) (R:=8^k) (by omega)
  intro t ht
  have div := Nat.dvd_add align (Nat.dvd_mul_left (8^k) t)
  obtain ⟨Q,r⟩ := div
  rw [Nat.mul_comm (8^k) Q] at r
  have high : Q*8^k<8^h := by
    have := Nat.mul_le_mul_right (8^k) ht
    have : 0<8^k := O.pow_pos k
    unfold J at r
    rw [Nat.pow_succ] at r size;omega
  have low : 8^h≤Q*8^k+8^(k+1) := by unfold J at r;omega
  rw [r]
  apply translate (c':=a) (d':=0) (H:=8^(k-7)) _ _
    (upperWord ha hk (O.pow_mono (by omega : k-7≤k)) (law k hk))
  · have e : O.s (Q*8^k+0)=O.s Q+O.s 0 := O.prefixSum Q k 0 (O.pow_pos k)
    rw [Nat.add_zero,O.s_zero,Nat.add_zero] at e
    rw [e];omega
  intro z hz
  have := crossing ha low high hz
  omega

/-- Descend from the first seven words to the last seven words.
    The peak is kept separate from the sharper endpoint bound. -/
theorem cascade {k : Nat} (ha : a=1 ∨ a=2) (law : DelayLaw a)
    (hk : 10≤k) (kh : k<h) (clock : i≤2)
    (small : x≤8^(h-8)) (tag : Tagged a a 0 i x) :
    ∀ ⦃j y⦄, Track a 0 i x j y → j≤8^h-8^k →
      y<8^h-8192 ∧ (j=8^h-8^k → y≤8^h-8^k+7*k) := by
  intro j y path time
  let J := 8^h-8^(k+1)
  have span : J+7*8^k=8^h-8^k := by
    have sz : 8^(k+1)≤8^h := O.pow_mono kh
    unfold J;rw [Nat.pow_succ] at sz ⊢;omega
  have big : 8^5≤8^k := O.pow_mono (by omega : 5≤k)
  have applyWord (t : Nat) (z : Nat) (lo : J≤t) (hx : z≤J+8^(k-7))
      (tr : Tagged a a 0 t z) (u : Track a 0 t z j y) :
      y<8^h-8192 ∧ (j=8^h-8^k → y≤8^h-8^k+7*k) := by
    have peak := seven ha law hk kh lo (by omega) hx tr u
    refine ⟨by omega,fun e => ?_⟩
    have := peak.2 (by omega)
    omega
  by_cases first : k+1=h
  · have sm : h-8=k-7 := by omega
    rw [sm] at small
    exact applyWord i x (by unfold J;rw [first];omega) (by omega) tag path
  have before : i≤J := by
    have := (show 2*8^(k+1)<8^h from O.double (by omega : k+1<h))
    unfold J;omega
  by_cases early : j<J
  · have r := cascade ha law (by omega : 10≤k+1) (by omega) clock small tag path (Nat.le_of_lt early)
    exact ⟨r.1,by omega⟩
  obtain ⟨v,l,u⟩ := path.cutAt before (by omega)
  have past := cascade ha law (by omega : 10≤k+1) (by omega) clock small tag l (Nat.le_refl _)
  have vb : v≤J+7*(k+1) := past.2 rfl
  have := growth (k-7) (by omega)
  exact applyWord J v (Nat.le_refl _) (by omega) (l.tagged tag) u
termination_by h-k
decreasing_by all_goals omega

theorem upper (ha : a=1 ∨ a=2) (law : DelayLaw a)
    (hh : 11≤h) (cap : M≤8^(h-8)) (code : A=if a=1 then 3 else 1) :
    UpperBound h a A M := by
  intro i x start ph
  have tag : Tagged a a 0 i x := ph.trans code
  have pre := cascade ha law (by decide : 10≤10) hh start.1
    (Nat.le_trans start.2.2 cap) tag
  apply endgame ha hh start.1 tag
  intro j y p le
  have t := pre p le
  exact ⟨t.1,fun e => by have := t.2 e;omega⟩

end Classification.Octal.Envelope
