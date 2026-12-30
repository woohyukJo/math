import Classification.General.Columns

/-! Prescribing digit sums of finitely many multiples. The only repetitions
imposed on the target data are i ↦ b*i. -/
namespace Classification.General

variable {b : Nat}

private def gap (b A B i : Nat) : Int :=
  (digits b (i*A) : Int) - (digits b (i*B) : Int)

private theorem digits_dvd (hb : 2 ≤ b) (x : Nat) :
    ((b-1 : Nat) : Int) ∣ (digits b x : Int) - x := by
  apply Int.dvd_of_emod_eq_zero
  rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.ofNat_emod, ← Int.ofNat_emod,
    digits_mod hb]

private theorem gap_dvd (hb : 2 ≤ b) {A B : Nat}
    (h : ((b-1 : Nat) : Int) ∣ gap b A B 1) (i : Nat) :
    ((b-1 : Nat) : Int) ∣ gap b A B i := by
  unfold gap at *
  simp only [Nat.one_mul] at h
  have d : ((b-1 : Nat) : Int) ∣ (A : Int) - B := by
    have := Int.dvd_sub h (Int.dvd_sub (digits_dvd hb A) (digits_dvd hb B))
    rw [show (A : Int)-B =
      (digits b A - (digits b B : Int)) - ((digits b A - (A : Int)) - (digits b B - (B : Int)))
      by omega]
    exact this
  obtain ⟨z,hz⟩ := d
  have prod : ((b-1 : Nat) : Int) ∣ (↑(i*A) : Int)-↑(i*B) := by
    rw [Int.ofNat_mul, Int.ofNat_mul, ← Int.mul_sub, hz]
    exact ⟨i*z, Int.mul_left_comm _ _ _⟩
  have p := Int.dvd_add (Int.dvd_sub (digits_dvd hb (i*A)) (digits_dvd hb (i*B))) prod
  rw [show (digits b (i*A) : Int) - digits b (i*B) =
    (digits b (i*A) - (↑(i*A) : Int) - (digits b (i*B) - (↑(i*B) : Int))) +
      ((↑(i*A) : Int)-↑(i*B)) by omega]
  exact p

private theorem gap_add (hb : 2 ≤ b) (N A B X Y : Nat) :
    ∃ E F, ∀ i ≤ N, gap b E F i = gap b A B i + gap b X Y i := by
  obtain ⟨E, he⟩ := pack_two hb N A X
  obtain ⟨F, hf⟩ := pack_two hb N B Y
  refine ⟨E, F, ?_⟩
  intro i hi
  unfold gap
  rw [he i hi, hf i hi]
  omega

private theorem gap_times (hb : 2 ≤ b) (N A B : Nat) (t : Int) :
    ∃ E F, ∀ i ≤ N, gap b E F i = gap b A B i * t := by
  have many (a c n : Nat) : ∃ E F, ∀ i ≤ N, gap b E F i = gap b a c i * n := by
    induction n with
    | zero =>
      refine ⟨0, 0, ?_⟩
      intro i _
      simp [gap]
    | succ n ih =>
      obtain ⟨x,y,hxy⟩ := ih
      obtain ⟨E,F,h⟩ := gap_add hb N x y a c
      refine ⟨E,F,?_⟩
      intro i hi
      rw [h i hi, hxy i hi, Int.ofNat_add, Int.mul_add]
      simp
  cases t with
  | ofNat n => exact many A B n
  | negSucc n =>
    obtain ⟨E,F,he⟩ := many A B (n+1)
    refine ⟨F,E,?_⟩
    intro i hi
    rw [Int.negSucc_eq, Int.mul_neg]
    have hk := he i hi
    rw [Int.ofNat_add, Int.natCast_one] at hk
    rw [← hk]
    unfold gap
    omega

private theorem prescribe_gap (hb : 2 ≤ b) (N : Nat) (T : Nat → Int)
    (mult : ∀ i, 0 < i → i ≤ N → ((b-1 : Nat) : Int) ∣ T i)
    (same : ∀ i, 0 < i → b*i ≤ N → T (b*i) = T i) :
    ∃ A B, ((b-1 : Nat) : Int) ∣ gap b A B 1 ∧
      ∀ i, 0 < i → i ≤ N → gap b A B i = T i := by
  induction N with
  | zero =>
    refine ⟨0, 0, by simp [gap], ?_⟩
    omega
  | succ n ih =>
    obtain ⟨A,B,hab,h⟩ := ih (fun i hi le => mult i hi (by omega))
      (fun i hi le => same i hi (by omega))
    by_cases hd : b ∣ n+1
    · refine ⟨A,B,hab,?_⟩
      intro i hi le
      by_cases lt : i ≤ n
      · exact h i hi lt
      have eq : n+1 = i := by omega
      rw [eq] at hd
      obtain ⟨k,rfl⟩ := hd
      have kp : 0 < k := Nat.pos_of_mul_pos_left hi
      have kn : k ≤ n := by
        have := Nat.mul_le_mul_right k hb
        omega
      have times (x : Nat) : digits b (b*k*x) = digits b (k*x) := by
        rw [Nat.mul_assoc, Nat.mul_comm b]
        simpa using digits_shift hb (k*x) 1
      rw [same k kp le, ← h k kp kn]
      unfold gap
      rw [times, times]
    obtain ⟨t,dt⟩ := Int.dvd_sub (mult (n+1) (by omega) (by omega))
      (gap_dvd hb hab (n+1))
    obtain ⟨X,Y,lo,hit⟩ := digit_column hb (Nat.succ_pos n) hd
    obtain ⟨U,V,hz⟩ := gap_times hb (n+1) X Y t
    obtain ⟨E,F,hf⟩ := gap_add hb (n+1) A B U V
    have hall (i : Nat) (hi : 0 < i) (le : i ≤ n+1) : gap b E F i = T i := by
      rw [hf i le, hz i le]
      by_cases lt : i ≤ n
      · have eq : gap b X Y i = 0 := by unfold gap; rw [lo i hi (by omega)]; omega
        rw [eq, Int.zero_mul, Int.add_zero, h i hi lt]
      have e : gap b X Y (n+1) = ((b-1 : Nat) : Int) := by
        unfold gap
        rw [hit, Int.ofNat_add]
        change ((digits b ((n+1)*Y) : Int) + ((b-1 : Nat) : Int)) - digits b ((n+1)*Y) = _
        omega
      rw [show i = n+1 by omega, e, ← dt]
      omega
    exact ⟨E,F, by rw [hall 1 (by omega) (by omega)]; exact mult 1 (by omega) (by omega), hall⟩

/-- A complemented low word gives the same constant for all multipliers,
including when the low word itself vanishes. -/
theorem digits_complemented_product (hb : 2 ≤ b) {i c l U : Nat}
    (hi : 0 < i) (hc : i-1 < b^c) (hl : i*U*b^c+(i-1) < b^l) :
    digits b (i*(b^l-1-U*b^c)) + digits b (i*U) = (b-1)*l := by
  have h : i*(b^l-1-U*b^c) =
      (i-1)*b^l+(b^l-1-(i*U*b^c+(i-1))) := by
    have h1 := Nat.mul_le_mul_right (b^l) hi
    rw [Nat.one_mul] at h1
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, ← Nat.mul_assoc, Nat.sub_mul, Nat.one_mul]
    omega
  have comp := digits_complement hb l _ hl
  rw [digits_prefix hb _ _ _ hc] at comp
  rw [h, digits_prefix hb _ _ _ (by omega)]
  omega

/-- Arbitrary prescribed changes on [1,N], up to a common translation.
The factor b in the input cannot be detected by the digit sum. -/
theorem interpolate (hb : 2 ≤ b) (N : Nat) (T : Nat → Int)
    (mult : ∀ i, 0 < i → i ≤ N → ((b-1 : Nat) : Int) ∣ T i)
    (same : ∀ i, 0 < i → b*i ≤ N → T (b*i) = T i) :
    ∃ v0 : Nat, ∀ v : Nat, v0 ≤ v → b-1 ∣ v → ∃ Z : Nat, 0 < Z ∧ b-1 ∣ Z ∧
      ∀ i, 0 < i → i ≤ N → (digits b (i*Z) : Int) = (v : Int) + T i := by
  obtain ⟨A,B,_,spec⟩ := prescribe_gap hb N T mult same
  by_cases hN : N = 0
  · refine ⟨0, fun _ _ _ => ⟨b-1, by omega, Nat.dvd_refl _, ?_⟩⟩
    omega
  let c := N
  let l0 := N*B*b^c+N
  refine ⟨(b-1)*l0+digits b B+1, ?_⟩
  intro v large hdiv
  obtain ⟨l, eq⟩ := hdiv
  have hl : l0 ≤ l := Nat.le_of_mul_le_mul_left (c:=b-1) (by omega) (by omega)
  have bp : N*B*b^c+N < b^l := Nat.lt_of_le_of_lt hl (pow_grows hb l)
  obtain ⟨Z, pack⟩ := pack_two hb N A (b^l-1-B*b^c)
  have all (i : Nat) (hi : 0 < i) (le : i ≤ N) :
      (digits b (i*Z) : Int) = (v : Int) + T i := by
    have t := Nat.mul_le_mul_right (b^c) (Nat.mul_le_mul_right B le)
    have high := pow_grows hb c
    have cut : i-1 < b^c := Nat.lt_of_le_of_lt (by omega) high
    have loss := digits_complemented_product hb (U:=B) (l:=l) hi cut (by omega)
    rw [pack i le, ← spec i hi le]
    unfold gap
    omega
  have once := all 1 (by decide) (by omega)
  rw [Nat.one_mul] at once
  have good : 0 < Z := by
    by_cases zero : Z = 0
    · rw [zero, digits_zero] at once
      have h := spec 1 (by decide) (by omega)
      unfold gap at h
      rw [Nat.one_mul, Nat.one_mul] at h
      omega
    omega
  have integ : ((b-1 : Nat) : Int) ∣ (digits b Z : Int) := by
    rw [once]
    exact Int.dvd_add (Int.ofNat_dvd.mpr ⟨l,eq⟩) (mult 1 (by decide) (by omega))
  have div : b-1 ∣ Z := by
    rw [Nat.dvd_iff_mod_eq_zero, ← digits_mod hb Z]
    exact Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp integ)
  exact ⟨Z, good, div, all⟩

end Classification.General
