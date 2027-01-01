import Classification.General.CenterAnchor

/-! Clock points on a hypothetical path missing its target. A placed
point also has a center, a tested order, and a safe coordinate. -/
namespace Classification.General.Center

structure Path (J : Job) (P u i : Nat) (x : Nat → Int) : Prop extends Data J where
  group : i%J.groups=J.g
  target : J.b^16 ∣ P
  below : ∀ t, u ≤ t → t ≤ P → x t < ↑P
  step : ∀ t, u ≤ t → t < P → 0 ≤ x t →
    x (t+1) = Chart.positive J.b J.a t (x t).toNat
  live : ∀ t, u ≤ t → t < V J.b → 0 ≤ x t → 0 ≤ x (t+1)

structure Point (J : Job) (P u i : Nat) (x : Nat → Int) (t : Nat) : Prop where
  started : u ≤ t
  time : t ≤ P
  positive : 0 ≤ x t
  normal : Chart.Normal J.b J.a ⟨t,x t⟩ (J.label i)

structure Site (J : Job) (P Z k t : Nat) : Prop where
  anchor : Anchor J.b Z k
  inside : Z < P
  low : beginAt J.b k ≤ (↑t-Z : Int)
  high : (↑t-Z : Int) ≤ V J.b

def Placed (J : Job) (P u i : Nat) (x : Nat → Int) (t : Nat) :=
  Point J P u i x t ∧ ∃ Z k, Site J P Z k t ∧
    Safe J (J.index i Z) k (↑t-Z) (x t-Z)

variable {J : Job} {P u i Z k t s : Nat} {x : Nat → Int}

theorem Site.next_limit (site : Site J P Z k t) (target : J.b^16 ∣ P) :
    Z+Q J.b ≤ P := by
  have mult : Q J.b ∣ P := Nat.dvd_trans (Nat.pow_dvd_pow _ (by decide : 3 ≤ 16)) target
  have lt := site.inside
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt site.inside) (Nat.dvd_sub mult site.anchor.cell)
  omega

theorem Site.early (site : Site J P Z k t) (d : Path J P u i x) : t < P := by
  have := site.next_limit d.target
  have := site.high
  have := (halves d.base).2.2.1
  omega

theorem Site.lower (site : Site J P Z k t) : -↑(U J.b) ≤ (↑t-Z : Int) := by
  have h := site.low
  unfold beginAt at h
  split at h <;> omega

theorem Site.at_next (site : Site J P Z k t) (clock : (↑t-Z : Int) < V J.b) :
    Site J P Z k (t+1) := by
  have := site.low
  exact ⟨site.anchor,site.inside,by omega,by omega⟩

variable (d : Path J P u i x)
include d

theorem Path.advance (point : Point J P u i x t)
    (order : t ≤ s) (top : s ≤ P) (pos : ∀ j, t ≤ j → j ≤ s → 0 ≤ x j) :
    Point J P u i x s := by
  have hb := d.base
  have start := point.started
  have miss : ExitEval.Miss J.b J.a P t x :=
    ⟨fun j l h => d.below j (by omega) h, fun j l h => d.step j (by omega) h⟩
  let y (j) := (x j).toNat
  have eq (j) (l : t ≤ j) (h : j ≤ s) : (y j : Int) = x j :=
    Int.toNat_of_nonneg (pos j l h)
  have path : ExactPortion J.b J.a t s y := by
    intro j l h
    rw [eq _ (by omega) h,miss.2 j l (by omega) (pos j l (by omega))]
  have norm := path.phase (by omega) (p:=J.label i) (by
    rw [eq t (Nat.le_refl _) order]; exact point.normal) s order (Nat.le_refl _)
  rw [eq s order (Nat.le_refl _)] at norm
  exact ⟨Nat.le_trans start order,top,pos s order (Nat.le_refl _),norm⟩

theorem Path.one (point : Point J P u i x t) (next : 0 ≤ x (t+1)) (early : t < P) :
    Point J P u i x (t+1) := by
  apply d.advance point (by omega) early
  intro j l h
  by_cases here : j=t
  · rw [here]; exact point.positive
  rwa [show j=t+1 by omega]

theorem Path.high (point : Point J P u i x t) (high : J.b^16 ∣ Z) (lt : Z < P)
    (start : Z ≤ t) (stop : t ≤ Z+J.b) (ge : ↑Z ≤ x t) :
    Placed J P u i x t := by
  have room := (halves d.base).1
  have anchor : Anchor J.b Z 16 := .inr ⟨rfl,high⟩
  have site : Site J P Z 16 t :=
    ⟨anchor,lt,by rw [beginAt,if_pos rfl]; omega,by omega⟩
  have tests := d.at_center d.group anchor.cell
  exact ⟨point, Z, 16,site,high_safe (tests.pass 16 (by decide) (by decide))
    (by omega) (by omega) (by omega) (by omega)⟩

end Classification.General.Center
