import Classification.General.PreUnitDelayStep

/-!
If a=d we may lower the floor by one for the single-scale result.
This gives two output cells and keeps the full input width. For
positive m=a-d the same proof gives exactly m+1 output cells.
-/
namespace Classification.General.PreUnitDelay

open Matched GroupTiming Physical.Pre OrderedCharge.Batch LinePortion

variable {b i m w L : Nat} {a d : Int} {allow : Int → Prop}
  {r : Obstruction.Row} {D : Requests.Data}

theorem steps (hb : 11 ≤ b) (hm : 1 ≤ m) (fit : m+1 ≤ w) (hw : w < b)
    (gap : a-d = ↑m) (cap : a ≤ ↑((b+2)/3 : Nat))
    (rot : ∀ k, 8 ≤ k → Rotates (b^k) allow)
    (peak : LinearPeak b d L allow)
    (unit : ∀ c, Realizes b c 0 allow → a ≤ c)
    (speed : ∀ c, Realizes b c 1 allow → a+m ≤ c)
    (first : ∃ n, ∀ k ≥ n, DigitBand.Excludes b (a-1) allow 0 w w 0 k) :
    ∃ N, ∀ k ≥ N, Step b m w a allow k := by
  obtain ⟨H,early⟩ := first
  obtain ⟨J,late⟩ := PreNarrow.uniform hb hm (by omega) gap cap rot peak unit speed (budget b L)
  obtain ⟨B,room⟩ := affine_pow (by omega : 2 ≤ b) (L*b) (L*(b+1))
  refine ⟨H+J+B+8+a.toNat,?_⟩
  intro k hk
  have tail : Narrow b m L a allow k := by
    intro lo hi x p order stop init seg ok phase
    exact late (k+1) (by omega) (Int.le_refl _) order stop init seg ok phase
  apply step (by omega) hm (by omega) hw (by omega : a-w ≤ d-1) (by omega)
    (early k (by omega)) tail (rot k (by omega)) peak
  rw [Nat.mul_succ b (k+1),Nat.add_assoc,Nat.mul_add L,← Nat.mul_assoc]
  exact room (k+1) (by omega)

noncomputable def extra (r : Obstruction.Row) (D : Requests.Data) (i : Nat) :=
  (unitAt r D i-localFloor D i).toNat

theorem bounds (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b) (hi : i < r.groups) :
    max 1 (extra r D i)+1 ≤ width D ∧ width D ≤ 16 := by
  have cov := Requests.record_covered mem
  have low := min_le_floor cov hi
  have high := (unit_spec cov hi).2.1
  have := SiteTiming.cap_le cov hi
  have := (room mem hb).2
  unfold width extra
  omega

theorem local_steps (mem : (r,D) ∈ Requests.records) (hb : 128 ≤ r.b)
    (peaks : PeakBatch.Peaks r D) (prices : Speeds r D) (hi : i < r.groups) :
    ∃ N, ∀ k ≥ N, Step r.b (max 1 (extra r D i)) (width D) (unitAt r D i) (Group r i) k := by
  let a := unitAt r D i
  let m := max 1 (extra r D i)
  have cov := Requests.record_covered mem
  have hr := (List.of_mem_zip mem).1
  have source := canonical mem peaks
  have cap := Int.le_trans (source.range i hi).2 (SiteTiming.cap_le cov hi)
  have upper : D.C ≤ ↑((r.b+2)/3 : Nat) := cov.shape.2.2.2.2.2.2.1
  obtain ⟨fit,thin⟩ := bounds mem hb hi
  obtain ⟨B,peak⟩ := peaks i hi
  have linear : LinearPeak r.b (localFloor D i) B (Group r i) := linear_of_top hr peak
  have slow : LinearPeak r.b (a-↑m) B (Group r i) := by
    intro c p lo hi x cheap le seg ok tag
    unfold a m extra at cheap
    exact linear (by omega : c ≤ localFloor D i-1) le seg ok tag
  have speed (c) (line : Realizes r.b c 1 (Group r i)) : a+m ≤ c := by
    have raw : (↑(D.speed[i]?.getD 0) : Int) ≤ c := prices i hi c line
    rw [local_speed mem hb hi] at raw
    have := speed_gap mem hb prices hi c line
    have high : D.speedMin ≥ D.C+3 := cov.shape.2.2.2.2.2.2.2.1
    unfold a m extra
    omega
  exact steps (by omega) (Nat.le_max_left _ _) fit (by omega)
    (by unfold a; omega : unitAt r D i-(a-↑m)=↑m) (by omega)
    (fun _ hk => rotates_group hr hk _) slow (source.valid i hi) speed
    (guard mem hb peaks prices hi (by omega) 0)

end Classification.General.PreUnitDelay
