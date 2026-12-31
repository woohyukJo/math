import Classification.General.BlockPath
import Classification.General.BlockLoss
import Classification.General.GridContinuity

/-!
BlockPotentials §3, forward direction. The graph supplies a bound on
the potential increase between two actual states. The missing first and
last blocks cost at most their original digit masses. Uniform continuity
of cumulative mass absorbs both costs in the strict integer margin.
-/

namespace Classification.General.Block

open Mass LinePortion
open OrderedCharge (weight)

def baseMass (b : Nat) := geom (weight b) b
def factor (b : Nat) := den (baseMass b) (b^(b-1))
def rateCost (b : Nat) (D : Data) (a : Nat) := scale b D a * D.C
def costLimit (b : Nat) (D : Data) (a : Nat) := b^a * D.S * (baseMass b)^(D.k-1)

/-- Integer form of the strict test at coefficient a. -/
def Margin (b : Nat) (D : Data) (a : Nat) :=
  factor b * costLimit b D a <
    (factor b - (b^(b-1))^3) * rateCost b D a

variable {r : Obstruction.Row} {D : Data} {g n x y l lo hi a b j d k p : Nat}
  {c : Int} {z : Weight} {f : Nat → Nat} {allow : Int → Prop}

theorem prefix_le (hb : 2 ≤ b) (hz : z.Valid) (fit : x ≤ b^n) :
    sumLevels (spatial z b n) x ≤ cumulative z b n x := by
  rw [← levelMass_cumulative hb hz fit]
  exact sumLevels_le (fun _ lt => spatial_le hb hz (Nat.lt_of_lt_of_le lt fit))

theorem suffix_le (hb : 2 ≤ b) (hz : z.Valid) (fit : y ≤ b^n) :
    mass z b n ≤ sumLevels (spatial z b n) y + (geom z b ^ n - cumulative z b n y) := by
  have sum : sumLevels (spatial z b n) y + sumLevels (lost z b n) y = cumulative z b n y := by
    rw [← sumLevels_plus,← levelMass_cumulative hb hz fit]
    exact sumLevels_congr (fun _ lt => Nat.add_sub_of_le
      (spatial_le hb hz (Nat.lt_of_lt_of_le lt fit)))
  have low : sumLevels (lost z b n) y ≤ loss z b n := sumLevels_mono _ fit
  have total := partition hb hz n
  omega

theorem Graph.start (G : Graph r g D) (fit : row r.b D x < r.b^n) :
    potential r D n l c lo x ≤
      D.C * cumulative (weight r.b) r.b n (row r.b D x+1) := by
  have hb : 2 ≤ r.b := Nat.le_trans (by decide) G.base
  apply Nat.le_trans _ (Nat.mul_le_mul_left D.C (prefix_le hb G.valid
    (show row r.b D x+1 ≤ r.b^n from fit)))
  rw [sumLevels,Nat.mul_add]
  apply Nat.add_le_add_left
  rw [Nat.mul_comm _ (price _ _ _ _ _ _)]
  exact Nat.mul_le_mul_right _ (G.price_le l c lo x)

theorem Graph.finish (G : Graph r g D) (fit : row r.b D y ≤ r.b^n) :
    D.C * mass (weight r.b) r.b n ≤ potential r D n l c hi y +
      D.C * (baseMass r.b ^ n - cumulative (weight r.b) r.b n (row r.b D y)) := by
  have hb : 2 ≤ r.b := Nat.le_trans (by decide) G.base
  have use := Nat.mul_le_mul_left D.C (suffix_le hb G.valid fit)
  rw [Nat.mul_add] at use
  exact Nat.le_trans use (Nat.add_le_add_right (Nat.le_add_right _ _) _)

theorem Graph.window (G : Graph r g D) (hr : r ∈ Obstruction.rows)
    (big : JumpBounds r.b D) (cheap : c ≤ a)
    (span : lo ≤ hi) (bound : hi ≤ r.b^(n+(D.k-1)))
    (path : ExactPortion r.b c lo hi f)
    (labels : Projection.Phases r.b c (Matched.Group r g) lo hi f)
    (inside : ∀ i, lo ≤ i → i ≤ hi → f i < r.b^(n+D.k)) :
    rateCost r.b D a * mass (weight r.b) r.b n ≤
      costLimit r.b D a * baseMass r.b ^ n + rateCost r.b D a *
        (cumulative (weight r.b) r.b n (row r.b D (f lo)+1) +
          (baseMass r.b ^ n - cumulative (weight r.b) r.b n (row r.b D (f hi)))) := by
  obtain ⟨_,⟨l,he,rfl⟩,phase⟩ := labels
  have hb : 2 ≤ r.b := Nat.le_trans (by decide) G.base
  have move := G.path hr big he cheap span bound path phase inside
  have first := G.start (lo:=lo) (l:=l) (c:=c)
    (row_lt hb (inside lo (Nat.le_refl _) span))
  have last := G.finish (hi:=hi) (l:=l) (c:=c)
    (Nat.le_of_lt (row_lt hb (inside hi span (Nat.le_refl _))))
  let B := scale r.b D a
  let L := cumulative (weight r.b) r.b n (row r.b D (f lo)+1)
  let R := baseMass r.b ^ n - cumulative (weight r.b) r.b n (row r.b D (f hi))
  unfold rateCost
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left B last)
  rw [Nat.mul_add]
  apply Nat.le_trans (Nat.add_le_add_right move _)
  apply Nat.le_trans (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left B first) _) _)
  change B*(D.C*L)+r.b^a*D.S*(baseMass r.b)^(n+(D.k-1))+B*(D.C*R) ≤
    costLimit r.b D a * baseMass r.b ^ n + B*D.C*(L+R)
  rw [costLimit, Nat.pow_add,Nat.mul_add (B*D.C)]
  exact Nat.le_of_eq (by ac_rfl)

/-- A strictly positive integer gap absorbs two small endpoint
contributions. All quantities here are unnormalized. -/
theorem gap_conflict {B F T X Y W L R : Nat}
    (pos : 0 < W) (strict : F*Y < (F-T)*B)
    (first : (2*(F*B)+1)*L ≤ W) (last : (2*(F*B)+1)*R ≤ W)
    (lower : (F-T)*W ≤ F*X) (upper : B*X ≤ Y*W+B*(L+R)) : False := by
  have low : F*(Y*W)+W ≤ F*(B*X) := by
    calc
      _ = (F*Y+1)*W := by rw [Nat.succ_mul,Nat.mul_assoc]
      _ ≤ (F-T)*B*W := Nat.mul_le_mul_right _ strict
      _ = B*((F-T)*W) := by ac_rfl
      _ ≤ B*(F*X) := Nat.mul_le_mul_left _ lower
      _ = _ := by ac_rfl
  have both := Nat.add_le_add first last
  rw [← Nat.mul_add,Nat.succ_mul,Nat.mul_assoc 2] at both
  have up := Nat.mul_le_mul_left F upper
  rw [Nat.mul_add, ← Nat.mul_assoc F B (L+R)] at up
  by_cases zero : L+R = 0
  · rw [zero,Nat.mul_zero] at up
    omega
  omega

end Classification.General.Block
