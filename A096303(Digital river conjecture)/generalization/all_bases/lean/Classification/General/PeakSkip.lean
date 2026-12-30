import Classification.General.PeakUpper

/-!
Two-digit reference checks for SuffixEntrance §3 and GeneratedCycles §4.
The outer coefficient a fixes both restart and entry heights. The tested
local coefficient c can be smaller, without changing either height.
-/

namespace Classification.General.PeakWord

/-- A local certificate indexed from zero. In the short tests the clock
length is b² and the input limit is b⁴. The more general signature lets
the same interface describe an explicitly evaluated individual cell. -/
structure LocalWord (b : Nat) (a c p : Int) (len limit entry exit : Nat)
    (y : Nat → Nat) : Prop where
  initial : ∀ z ≤ entry, Chart.Normal b c ⟨0, ↑z⟩ p → z ≤ y 0
  restart : ∀ t ≤ len, ∀ z ≤ floor b a, Chart.Normal b c ⟨t, ↑z⟩ p → z ≤ y t
  step : ∀ t < len, ∀ z ≤ y t, Chart.Normal b c ⟨t, ↑z⟩ p →
    Chart.positive b c t z ≤ ↑(y (t+1))
  small : ∀ t < len, y t < limit
  last : y len ≤ exit

abbrev Short (b : Nat) (a c p : Int) (y : Nat → Nat) :=
  LocalWord b a c p (b^2) (b^4) (start b a) (floor b a) y

def ShortChecked (b : Nat) (a c : Int) : Prop :=
  ∀ p : Int, ∃ y : Nat → Nat, Short b a c p y

variable {b len limit entry exit t u : Nat} {a c c₀ p q : Int} {y : Nat → Nat}

private theorem change_tag (eq : p % ↑(b-1) = q % ↑(b-1))
    (h : Chart.Normal b c ⟨t, ↑u⟩ p) : Chart.Normal b c ⟨t, ↑u⟩ q := by
  unfold Chart.Normal at h ⊢
  rw [h, Int.mul_emod, eq, ← Int.mul_emod]

theorem LocalWord.congr (word : LocalWord b a c p len limit entry exit y)
    (eq : q % ↑(b-1) = p % ↑(b-1)) : LocalWord b a c q len limit entry exit y :=
  ⟨fun _ hz norm => word.initial _ hz (change_tag eq norm),
   fun _ ht _ hz norm => word.restart _ ht _ hz (change_tag eq norm),
   fun _ ht _ hz norm => word.step _ ht _ hz (change_tag eq norm),
   word.small, word.last⟩

/-- Only the b-1 residue representatives need to be tested. -/
theorem ShortChecked.of_representatives (hb : 2 ≤ b)
    (tests : ∀ i : Nat, i < b-1 → ∃ y, Short b a c ↑i y) : ShortChecked b a c := by
  intro p
  have hp : 0 < (↑(b-1) : Int) := by omega
  have hnon := Int.emod_nonneg p (by omega : (↑(b-1) : Int) ≠ 0)
  have hlt := Int.emod_lt_of_pos p hp
  obtain ⟨y, word⟩ := tests (p % ↑(b-1)).toNat (by omega)
  exact ⟨y, word.congr (by rw [Int.toNat_of_nonneg hnon, Int.emod_emod])⟩

/- For a small coefficient decrease, add η to every comparison bound.
It suffices to translate only admissible smaller inputs. -/
theorem LocalWord.translate (word : LocalWord b a c₀ p len limit entry exit y)
    (hb : 2 ≤ b) (hc₀ : c₀ ≤ 1) {η : Nat} (eq : c + η = c₀) :
    LocalWord b a c p len (limit+η) entry (exit+η) (fun t => y t + η) := by
  constructor
  · intro z hz norm
    by_cases low : z < η
    · omega
    have ht := shift_phase eq (Nat.le_of_not_lt low) norm
    have := word.initial _ (by omega : z-η ≤ entry) ht
    omega
  · intro i hi z hz norm
    by_cases low : z < η
    · omega
    have ht := shift_phase eq (Nat.le_of_not_lt low) norm
    have := word.restart i hi _ (by omega : z-η ≤ floor b a) ht
    omega
  · intro i hi z hz norm
    by_cases low : z < η
    · have h := digit_translate hb 0 z
      rw [Nat.zero_add, digits_zero] at h
      unfold Chart.positive
      omega
    have ht := shift_phase eq (Nat.le_of_not_lt low) norm
    have step := word.step i hi _ (by omega : z-η ≤ y i) ht
    have hd := digit_translate hb (z-η) η
    rw [Nat.sub_add_cancel (Nat.le_of_not_lt low)] at hd
    unfold Chart.positive at step ⊢
    omega
  · exact fun i hi => Nat.add_lt_add_right (word.small i hi) _
  · exact Nat.add_le_add_right word.last _

theorem LocalWord.weaken (word : LocalWord b a c p len limit entry exit y)
    {limit' entry' exit' : Nat} (cap : limit ≤ limit') (hin : entry' ≤ entry)
    (hout : exit ≤ exit') : LocalWord b a c p len limit' entry' exit' y :=
  ⟨fun z hz => word.initial z (Nat.le_trans hz hin), word.restart, word.step,
   fun t ht => Nat.lt_of_lt_of_le (word.small t ht) cap, Nat.le_trans word.last hout⟩

/-- When the decrease covers V-H, the constant ceiling V is invariant.
The invariant used here includes the larger V-H = 2D when a = 1. -/
theorem invariant_local (hb : 11 ≤ b) (ha : a ≤ 1) (low : c + gap b a ≤ a) (p : Int) :
    LocalWord b a c p (b^2) (b^4 + 2*(b-1)) (start b a) (start b a)
      (fun _ => start b a) := by
  have hcap := Nat.lt_of_lt_of_le (start_lt hb ha)
    (Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 2 ≤ 4))
  exact ⟨fun _ le _ => le, fun _ _ _ le _ => Nat.le_trans le (Nat.le_add_right _ _),
    fun t _ _ le _ => invariant_step hb ha low le t, fun _ _ => by omega, Nat.le_refl _⟩

/-- A successful short reference applies at every lower coefficient,
returning to V and keeping all intermediate inputs below b⁴+2D. -/
theorem ShortChecked.lower (check : ShortChecked b a c₀) (hb : 11 ≤ b)
    (ha : a ≤ 1) (ref : c₀ ≤ a) (cheap : c ≤ c₀) (p : Int) :
    ∃ y, LocalWord b a c p (b^2) (b^4 + 2*(b-1)) (start b a) (start b a) y := by
  by_cases low : c + gap b a ≤ a
  · exact ⟨_, invariant_local hb ha low p⟩
  obtain ⟨y, word⟩ := check p
  let η := (c₀-c).toNat
  have eq : c + η = c₀ := by unfold η; omega
  have hgap : gap b a ≤ 2*(b-1) := by unfold gap; split <;> omega
  have moved := word.translate (by omega) (by omega) eq
  exact ⟨_, moved.weaken (by omega) (Nat.le_refl _) (by unfold start; omega)⟩

theorem skip_room (hb : 11 ≤ b) : b^4 + 2*(b-1) ≤ b^5-(b-1) := by
  have h := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 4)
  rw [Nat.pow_one] at h
  have := Nat.mul_le_mul_left (b^4) hb
  rw [Nat.pow_succ b 4]
  omega

end Classification.General.PeakWord
