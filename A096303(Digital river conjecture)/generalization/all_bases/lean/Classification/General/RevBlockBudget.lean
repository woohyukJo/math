import Classification.General.RevBlockPath
import Classification.General.RevBlockPrefix

/-!
Compare the two spatial prefixes and the clock prefix in a common
four-digit grid. The actual path can be arbitrarily long. Extra digits
of the common denominator cancel out of the three mass terms.
-/
namespace Classification.General.RevBlock
open Mass Block
open OrderedCharge (weight)

variable {r : Obstruction.Row} {D : Data} {b lo hi x y m n e j u : Nat}
  {a A : Int} {f : Nat → Nat} {z : Weight}

def Pay (b C S : Nat) (a : Int) (x y u : Nat) : Prop :=
  let z := weight b
  let F := factor b
  let T := b^(b-1)
  let G := baseMass b
  F * (divr b a * (C * (cumulative z b 4 x * T^2)) +
    num b a*S*(cumulative z b 4 u * G^2)) <
    divr b a*C*((F-T^3)*(cumulative z b 4 y * T^2))

theorem Graph.begin (G : Graph r D) (fit : x ≤ r.b^n)
    (init : row r.b D (f lo)+1 ≤ x) :
    potential r D n e lo (f lo) ≤ D.C*cumulative (weight r.b) r.b n x := by
  have hb := G.base
  exact Nat.le_trans (G.upper _ _ _ _) (Nat.mul_le_mul_left _ (Nat.le_trans
    (sumLevels_mono _ init) (prefix_le (by omega) G.valid fit)))

theorem Graph.end_bound (G : Graph r D) (fit : y ≤ r.b^n)
    (high : y ≤ row r.b D (f hi)) :
    D.C*((factor r.b-(r.b^(r.b-1))^3)*cumulative (weight r.b) r.b n y) ≤
      factor r.b*potential r D n e hi (f hi) := by
  have hb := G.base
  have heavy := OrderedCharge.heavy hb
  have room : (weight r.b).q^(r.b-1) ≤ geom (weight r.b) r.b := by
    change r.b^(r.b-1) ≤ _
    omega
  have kept := prefix_bound (by omega : 2 ≤ r.b) G.valid room fit
  apply Nat.le_trans (Nat.mul_le_mul_left D.C kept)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _
    (sumLevels_mono _ high)) (lower r D n e hi _))

theorem Graph.budget (G : Graph r D) (hr : r ∈ Obstruction.rows) (big : JumpBounds r.b D)
    (cheap : a ≤ A) (span : lo ≤ hi) (path : Portion r A lo hi f)
    (inside : ∀ i, lo ≤ i → i ≤ hi → row r.b D (f i) < r.b^n)
    (init : row r.b D (f lo)+1 ≤ x) (final : y ≤ row r.b D (f hi)) (time : hi-lo ≤ u)
    (fx : x ≤ r.b^n) (fy : y ≤ r.b^n) (ft : u ≤ r.b^n) :
    let z := weight r.b
    let F := factor r.b
    let T := r.b^(r.b-1)
    divr r.b a*D.C*((F-T^3)*cumulative z r.b n y) ≤
      F*(divr r.b a*(D.C*cumulative z r.b n x)+num r.b a*D.S*cumulative z r.b n u) := by
  have hb := G.base
  obtain ⟨e,bound⟩ := G.path hr big cheap span (Nat.le_trans time ft) inside path
  have start := G.begin (e:=e) fx init
  have finish := G.end_bound (e:=e) fy final
  have clock := sumLevels_mono (levelMass (weight r.b) r.b n) time
  rw [levelMass_cumulative (by omega) G.valid ft] at clock
  dsimp only
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ finish)
  rw [Nat.mul_left_comm (divr r.b a)]
  exact Nat.mul_le_mul_left _ (Nat.le_trans bound (Nat.add_le_add
    (Nat.mul_le_mul_left _ start) (Nat.mul_le_mul_left _ clock)))

theorem refine_scale (hb : 2 ≤ b) (hz : z.Valid) (fx : x ≤ b^4)
    (m e : Nat) :
    cumulative z b (4+m+e) (x*b^m) =
      cumulative z b 4 x*(geom z b)^m*(z.q^(b-1))^e := by
  have low := Nat.mul_le_mul_right (b^m) fx
  rw [← Nat.pow_add] at low
  have high := Nat.le_trans low (Nat.pow_le_pow_right (by omega : 0 < b) (Nat.le_add_right _ e))
  rw [← levelMass_cumulative hb hz high,← cumulative_refine z (by omega) fx,
    ← levelMass_cumulative hb hz low,← sumLevels_mul_right]
  exact sumLevels_congr fun _ lt => levelMass_scale hb z (Nat.lt_of_lt_of_le lt low) e

private theorem deep (hb : 2 ≤ b) (hi n : Nat) (f : Nat → Nat) :
    ∃ e, ∀ i ≤ hi, f i < b^(n+e) := by
  induction hi with
  | zero =>
    refine ⟨f 0,?_⟩
    intro i h
    rw [show i=0 by omega]
    exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (pow_grows hb _)
  | succ hi ih =>
    obtain ⟨e,bound⟩ := ih
    refine ⟨e+f (hi+1),?_⟩
    intro i le
    by_cases eq : i=hi+1
    · rw [eq]
      exact Nat.lt_of_le_of_lt (by omega : f (hi+1) ≤ n+(e+f (hi+1))) (pow_grows hb _)
    exact Nat.lt_of_lt_of_le (bound i (by omega))
      (Nat.pow_le_pow_right (by omega) (by omega))

theorem Graph.impossible (G : Graph r D) (hr : r ∈ Obstruction.rows)
    (big : JumpBounds r.b D) (cheap : a ≤ A) (span : lo ≤ hi) (path : Portion r A lo hi f)
    (init : row r.b D (f lo)+1 ≤ x*r.b^m) (final : y*r.b^m ≤ row r.b D (f hi))
    (time : hi-lo ≤ u*r.b^(m+2))
    (fx : x ≤ r.b^4) (fy : y ≤ r.b^4) (ft : u ≤ r.b^4)
    (paid : Pay r.b D.C D.S a x y u) : False := by
  have hb : 2 ≤ r.b := Nat.le_trans (by decide) G.base
  have pos : 0 < r.b := by omega
  let z := weight r.b
  let T := r.b^(r.b-1)
  let L := baseMass r.b
  obtain ⟨e,cap⟩ := deep hb hi (4+(m+2)) (fun i => row r.b D (f i))
  have fit (v k) (hv : v ≤ r.b^4) (hk : k ≤ m+2) : v*r.b^k ≤ r.b^(4+(m+2)+e) := by
    rw [Nat.pow_add r.b (4+(m+2)), Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul hv (Nat.pow_le_pow_right pos hk))
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos pos))
  have limit := G.budget hr big cheap span path (fun i _ h => cap i h) init final time
    (fit x m fx (by omega)) (fit y m fy (by omega)) (fit u (m+2) ft (by omega))
  have xx (v : Nat) (hv : v ≤ r.b^4) :
      cumulative z r.b (4+(m+2)+e) (v*r.b^m) =
      cumulative z r.b 4 v * T^2 * (L^m*T^e) := by
    rw [show 4+(m+2)+e=4+m+(2+e) by omega,
      refine_scale hb G.valid hv, Nat.pow_add _ 2 e]
    change cumulative z r.b 4 v * L^m * (T^2*T^e) = _
    ac_rfl
  have uu : cumulative z r.b (4+(m+2)+e) (u*r.b^(m+2)) =
      cumulative z r.b 4 u * L^2 * (L^m*T^e) := by
    rw [refine_scale hb G.valid ft, Nat.pow_add _ m 2]
    change cumulative z r.b 4 u * (L^m*L^2) * T^e = _
    ac_rfl
  dsimp only at limit
  rw [xx x fx,xx y fy,uu] at limit
  have positive : 0 < L^m*T^e :=
    Nat.mul_pos (Nat.pow_pos (geom_pos G.valid pos)) (Nat.pow_pos (Nat.pow_pos pos))
  have gap := Nat.mul_lt_mul_of_pos_right paid positive
  apply Nat.not_le_of_gt gap
  simp only [Nat.mul_assoc,Nat.add_mul] at limit ⊢
  exact limit

end Classification.General.RevBlock
