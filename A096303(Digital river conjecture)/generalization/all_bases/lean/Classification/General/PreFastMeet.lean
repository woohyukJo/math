import Classification.General.PreFastWindow

/-! NextFastTable §3 for ordinary launches at the second price.
There is no lower bound on the launch height. Each ordinary prefix
stays below 3B, and two complete prefixes with the same parameter
agree by the second deadline. -/
namespace Classification.General.PreFast
open Matched LinePortion
open PreTerminal (Mark)

def Small (b k : Nat) (x : Nat → Nat) := 10*x 0 ≤ 3*b^(k+1)

structure Merges (b a : Nat) (allow : Int → Prop) (k : Nat) : Prop where
  below : ∀ {t : Nat} {x : Nat → Nat} {p : Int},
    t ≤ 2*b^k → Small b k x → ExactPortion b a 0 t x → allow p →
    PortionPhase b a 0 t x p → x t < 3*b^(k+1)
  join : ∀ {x y : Nat → Nat} {p : Int},
    Small b k x → Small b k y → ExactPortion b a 0 (2*b^k) x →
    ExactPortion b a 0 (2*b^k) y → allow p → PortionPhase b a 0 (2*b^k) x p →
    PortionPhase b a 0 (2*b^k) y p → x (2*b^k)=y (2*b^k)

variable {r : Obstruction.Row} {i g k a T W M L : Nat}
    {P : Mark → Prop} {d p : Int} {x y : Nat → Nat}

theorem join (table : PreNext.Table r i a T W M P) (large : M ≤ k)
    (left : ExactPortion r.b a (r.b^k) (2*r.b^k) x)
    (right : ExactPortion r.b a (r.b^k) (2*r.b^k) y) (ok : Group r i p)
    (lx : Band r.b k x) (ly : Band r.b k y)
    (nx : Chart.Normal r.b a ⟨r.b^k,x (r.b^k)⟩ p)
    (ny : Chart.Normal r.b a ⟨r.b^k,y (r.b^k)⟩ p) : x (2*r.b^k)=y (2*r.b^k) := by
  have stage := table.stages k large
  have hb := stage.hb
  have rot := stage.rot _ (Nat.dvd_refl _) _ ok
  obtain ⟨t,lt,eq,low⟩ := table.meet large (signed hb lx nx) (signed hb ly ny) rot rot rfl
  have fit : r.b^k+t ≤ 2*r.b^k := by omega
  rw [← agree hb left lx nx fit lt (fun j l => (low j l).1),
    ← agree hb right ly ny fit lt (fun j l => (low j l).2)] at eq
  unfold localHeight at eq
  exact PreTerminal.agree (left.restrict (Nat.le_add_right _ t) (Nat.le_refl _))
    (right.restrict (Nat.le_add_right _ t) (Nat.le_refl _)) (by omega) fit (Nat.le_refl _)

theorem merges (table : PreNext.Table r i (g+1) T W M P) (large : M ≤ k+1)
    (upper : Cap r.b g d (Group r i) L k)
    (lower : PreFourth.Lower r.b (g+1) (Group r i) (k+2)) :
    Merges r.b (g+1) (Group r i) (k+1) := by
  have s := table.stages _ large
  have size : PreNext.entry (k+1) < r.b^(k+2) :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) s.square
  constructor
  · intro t x p endtime small path ok phase
    change x t < 3*r.b^(k+2)
    by_cases short : t ≤ r.b^(k+1)
    · have := upper.upper path ok phase small short
      omega
    have init := band s upper lower (path.restrict (Nat.le_refl _) (by omega)) ok
      (phase.restrict (Nat.le_refl _) (by omega)) small
    have := through s (path.restrict (Nat.zero_le _) (Nat.le_refl _)) init ok
      (phase _ (Nat.zero_le _) (by omega)) (by omega) endtime
    change x t ≤ 2*r.b^(k+2)+PreNext.entry (k+1) at this
    omega
  intro x y p smallx smally l u ok phase tag
  have time : r.b^(k+1) ≤ 2*r.b^(k+1) := by omega
  exact join table large (l.restrict (Nat.zero_le _) (Nat.le_refl _))
    (u.restrict (Nat.zero_le _) (Nat.le_refl _)) ok
    (band s upper lower (l.restrict (Nat.le_refl _) time) ok
      (phase.restrict (Nat.le_refl _) time) smallx)
    (band s upper lower (u.restrict (Nat.le_refl _) time) ok
      (tag.restrict (Nat.le_refl _) time) smally)
    (phase _ (Nat.zero_le _) time) (tag _ (Nat.zero_le _) time)

theorem ordinary_from {R₀ : Nat} (hr : PreTag.Tower r R₀) (hb : 128 ≤ r.b)
    (span : Radix.Wide.Span r.b g d) (price : g+1 ≤ r.b)
    (peak : LinearPeak r.b d L (Group r i))
    (fast : ∀ c, Realizes r.b c 1 (Group r i) → ↑g ≤ c)
    (table : PreNext.Table r i (g+1) T W M P)
    (lower : ∃ N, ∀ n ≥ N, PreFourth.Lower r.b (g+1) (Group r i) n) :
    ∃ N, ∀ k ≥ N, Merges r.b (g+1) (Group r i) k := by
  obtain ⟨I,upper⟩ := caps hb span price (fun _ hi => hr.rotates hi i) peak fast
  obtain ⟨J,below⟩ := lower
  refine ⟨I+J+M+1,?_⟩
  intro k large
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  exact merges table (by omega) (upper s (by omega)) (below (s+2) (by omega))

theorem ordinary (hr : r ∈ Obstruction.rows) (hb : 128 ≤ r.b)
    (span : 5*((g:Int)-d) ≤ 3*(r.b:Int)) (price : g+1 ≤ r.b)
    (peak : LinearPeak r.b d L (Group r i))
    (fast : ∀ c, Realizes r.b c 1 (Group r i) → ↑g ≤ c)
    (table : PreNext.Table r i (g+1) T W M P)
    (lower : ∃ N, ∀ n ≥ N, PreFourth.Lower r.b (g+1) (Group r i) n) :
    ∃ N, ∀ k ≥ N, Merges r.b (g+1) (Group r i) k :=
  ordinary_from (PreTag.checked hr) hb (.inl span) price peak fast table lower

end Classification.General.PreFast
