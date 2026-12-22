import Classification.Decimal.WordBound

namespace Classification.Decimal.Envelope

variable {h k i x M : Nat}

theorem nine (data : Cell.DataOK) (hk : 8≤k) (kh : k<h) :
    let J := 10^h-10^(k+1)
    Block 2 0 J (9*10^k) J (10^(k-3)) (8*10^k+(2*10^k-1)) (8*10^k+(10^k+margin k)) := by
  intro J
  have large : 300*(k-3)+600<10^(k-3) := Reverse.growth D _ (by omega)
  have cap : margin k≤10^(k-3) := by
    have : 10^(k-4)≤10^(k-3) := D.pow_mono (by omega : k-4≤k-3)
    unfold margin;split <;> omega
  have align : 10^k ∣ J := Nat.dvd_sub (Nat.pow_dvd_pow 10 (Nat.le_of_lt kh))
    (Nat.pow_dvd_pow 10 (by omega))
  have size : 10^(k+1)≤10^h := D.pow_mono kh
  apply concat (n:=8) (R:=10^k) (by omega)
  intro t ht
  obtain ⟨Q,r⟩ := Nat.dvd_add align (Nat.dvd_mul_left (10^k) t)
  rw [Nat.mul_comm (10^k) Q] at r
  have high : Q*10^k<10^h := by
    have := Nat.mul_le_mul_right (10^k) ht
    have : 0<10^k := D.pow_pos k
    unfold J at r
    rw [Nat.pow_succ] at r size;omega
  have low : 10^h≤Q*10^k+10^(k+1) := by unfold J at r;omega
  rw [r]
  apply translate (c':=2) (d':=0) (H:=10^(k-3)) _ _ (upperWord data hk)
  · have e : D.s (Q*10^k+0)=D.s Q+D.s 0 := D.prefixSum Q k 0 (D.pow_pos k)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero] at e
    rw [e];omega
  intro z hz
  have := crossing low high hz
  omega

theorem cascade {k : Nat} (data : Cell.DataOK)
    (hk : 8≤k) (kh : k<h) (clock : i≤2)
    (small : x≤10^(h-4)) (tag : Tagged 2 0 i x) :
    ∀ ⦃j y⦄, Track 2 0 i x j y → j≤10^h-10^k →
      y<10^h ∧ (j=10^h-10^k → y≤10^h-10^k+margin k) := by
  intro j y path time
  let J := 10^h-10^(k+1)
  have span : J+9*10^k=10^h-10^k := by
    have sz : 10^(k+1)≤10^h := D.pow_mono kh
    unfold J;rw [Nat.pow_succ] at sz ⊢;omega
  have big : 10^5≤10^k := D.pow_mono (by omega : 5≤k)
  have applyWord (t : Nat) (z : Nat) (lo : J≤t) (hx : z≤J+10^(k-3))
      (tr : Tagged 2 0 t z) (u : Track 2 0 t z j y) :
      y<10^h ∧ (j=10^h-10^k → y≤10^h-10^k+margin k) := by
    have g : 10^k≤10^h := D.pow_mono (by omega : k≤h)
    have peak := nine data hk kh lo (by omega) hx tr u
    refine ⟨by omega,fun e => ?_⟩
    have := peak.2 (by omega)
    omega
  by_cases first : k+1=h
  · have sm : h-4=k-3 := by omega
    rw [sm] at small
    exact applyWord i x (by unfold J;rw [first];omega) (by omega) tag path
  have before : i≤J := by
    have := (show 2*10^(k+1)<10^h from D.double (by omega : k+1<h))
    unfold J;omega
  by_cases early : j<J
  · have r := cascade data (by omega : 8≤k+1) (by omega) clock small tag path (Nat.le_of_lt early)
    exact ⟨r.1,by omega⟩
  obtain ⟨v,l,u⟩ := path.cutAt before (by omega)
  have past := cascade data (by omega : 8≤k+1) (by omega) clock small tag l (Nat.le_refl _)
  have vb : v≤J+margin (k+1) := past.2 rfl
  rw [margin,if_neg (by omega),show k+1-4=k-3 by omega] at vb
  exact applyWord J v (Nat.le_refl _) (by omega) (l.tagged tag) u
termination_by h-k
decreasing_by all_goals omega

theorem upper (data : Cell.DataOK) (hh : 9≤h) (cap : M≤10^(h-4)) : UpperBound h M := by
  intro i x start ph
  have tag : Tagged 2 0 i x := by
    rw [Ascend.allowed,decide_eq_true_eq] at ph
    unfold Tagged phase;omega
  have pre := cascade data (by decide : 8≤8) hh start.1
    (Nat.le_trans start.2.2 cap) tag
  apply endgame terminal hh start.1 tag
  intro j y p le
  have t := pre p le
  exact ⟨t.1,fun e => t.2 e⟩

end Classification.Decimal.Envelope
