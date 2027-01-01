import Classification.General.PreInnerFinal
import Classification.General.PreInnerStart
import Classification.General.PreInnerProjection

/-!
The delayed signed lower estimate for every sufficiently large order,
uniformly in the stable nonzero phase. The remaining comparison input
for the physical inner cell is the pair of coarse upper exclusions.
-/
namespace Classification.General.PreInner

open Reverse

variable {b h i n t v ℓ K : Nat} {A p z : Int} {x : Nat → Int}

theorem lag_cost (hb : 128 ≤ b) (hℓ : ℓ ≤ b*(4*n+4)) (hn : 0 < n)
    (lag : Lag b n (t-ℓ) z) : ↑(b*t : Nat) ≤ z + ↑(b^3*n : Nat) := by
  obtain ⟨k,hk,_,_,line⟩ := lag
  rw [Nat.mul_sub] at line
  have charge : b*ℓ ≤ 8*(b^2*n) := by
    have le := Nat.le_trans hℓ (Nat.mul_le_mul_left b (by omega : 4*n+4 ≤ 8*n))
    have := Nat.mul_le_mul_left b le
    rwa [← Nat.mul_assoc,← Nat.pow_two,Nat.mul_left_comm] at this
  have extra := Nat.mul_le_mul (Nat.sub_le b 1) hk
  have small := Nat.le_mul_of_pos_right b hn
  have order := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 2)
  rw [Nat.pow_one] at order
  have old := Nat.mul_le_mul_right n order
  have big := Nat.mul_le_mul_right (b^2*n) hb
  rw [← Nat.mul_assoc b,show b*b^2=b^3 from Nat.pow_succ'.symm] at big
  omega

theorem Run.early (R : Run b (h+2) i (b^(h+1)) A x) (band : Band b A) (wide : Wide b h)
    (hℓ : 1 ≤ ℓ) (high : ↑(8*b^3 : Nat)+2 ≤ A+↑((b-1)*ℓ))
    (hv : 6 ≤ v) (scale : h = ℓ+v+2)
    (rev : Reverse.Bounded b (-A) ((b-1)*(h+2)) ((b-1)*(h+2)+(h+2)))
    (stable : Projection.StableNonzero b p)
    (phase : ∀ t, i ≤ t → t < b^(h+1) → Chart.Normal b A ⟨t,x t⟩ p)
    (start : i ≤ b^v) (low : -↑(b^v : Nat) ≤ x (b^v)) : False := by
  have hb := band.base
  have hb' : 11 ≤ b := by omega
  have pay := band.margin
  let M := b^(ℓ+(v+1))
  let T := (b-2)*b^h
  have first : b^(v+1)+2 ≤ M := by
    have lo := Nat.pow_le_pow_right (by omega : 0 < b) hℓ
    rw [Nat.pow_one] at lo
    have big := Nat.mul_le_mul_right (b^(v+1)) (by omega : 3 ≤ b^ℓ)
    have := Nat.pow_pos (by omega : 0 < b) (n := v+1)
    unfold M
    rw [Nat.pow_add b ℓ]
    omega
  have length : M+M ≤ T := by
    have le : M ≤ b^h := Nat.pow_le_pow_right (by omega) (by omega)
    have hi := Nat.mul_le_mul_right (b^h) (by omega : 2 ≤ b-2)
    unfold T
    omega
  have stop : T < b^(h+1) := by
    rw [Nat.pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (by omega : b-2 < b) (Nat.pow_pos (by omega))
  have limit : (b-1)*(h+2)+(h+2) < b^((h+2)/4) := by
    rw [← Nat.succ_mul,show (b-1).succ=b by omega]
    have fit := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 3)
    rw [Nat.pow_one] at fit
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ fit) wide.tiny
  obtain ⟨s,hs,hs',init⟩ := R.first_launch hb' pay hv (by omega) start
    (by change b^(v+1)+2 < b^(h+1); omega) low rev limit
  obtain ⟨r,u,bound,l,d,launch⟩ := R.shorten hb' pay hℓ high
    (show T < b^(h+2-1) from stop) init hs (by omega : s ≤ M) (Nat.dvd_refl _) length
  have lag := R.shift hb' pay rfl launch l d stop
  have endpt := lag_cost hb bound (by omega) lag
  rw [show b*T = (b-2)*b^(h+1) by unfold T; rw [Nat.mul_left_comm,Nat.pow_succ']] at endpt
  exact R.finish band wide stable phase (Nat.le_trans l d) endpt

def depthGain (b : Nat) := 8*b^3+2
def denominator (b : Nat) := 10*b^(depthGain b+4)

theorem denominator_large (hb : 2 ≤ b) : 6*b ≤ denominator b := by
  have := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 1 ≤ depthGain b+4)
  rw [Nat.pow_one] at this
  unfold denominator
  omega

theorem input_size (hb : 2 ≤ b) (hK : denominator b ≤ K) (size : n = depthGain b+4+v) :
    10*(b^n/K) ≤ b^v := by
  have fit := Nat.le_trans (Nat.mul_le_mul_right (b^n/K) hK) (Nat.mul_div_le _ _)
  rw [show denominator b = 10*b^(depthGain b+4) from rfl,Nat.mul_comm 10,
      Nat.mul_assoc] at fit
  have width : b^n = b^(depthGain b+4)*b^v := by rw [← Nat.pow_add, size]
  have e : b^(depthGain b+4)*(10*(b^n/K)) ≤ b^(depthGain b+4)*b^v :=
    Nat.le_trans fit (Nat.le_of_eq width)
  exact Nat.le_of_mul_le_mul_left e (Nat.pow_pos (by omega))

/-- No upper comparison estimate is needed for the strictly positive lead. -/
theorem Band.prompt (band : Band b A) (hK : denominator b ≤ K) :
    ∃ N, ∀ n ≥ N, Prompt b n K A := by
  have hb := band.base
  have hb' : 2 ≤ b := by omega
  have ha := band.price
  obtain ⟨M,hM⟩ := eventual_wide hb'
  obtain ⟨J,hJ⟩ := Reverse.affine_tight hb' (-A) (by omega : 0 < b-1) 0
    (k := 1) (by decide)
  simp only [Nat.add_zero,Nat.div_one] at hJ
  refine ⟨M+J+depthGain b+10, ?_⟩
  intro n hn
  obtain ⟨h,e⟩ := Nat.le.dest (by omega : 2 ≤ n)
  rw [Nat.add_comm] at e
  subst n
  obtain ⟨v,scale⟩ := Nat.le.dest (by omega : depthGain b+4 ≤ h+2)
  have hv : 6 ≤ v := by omega
  have margin : 1 ≤ depthGain b := by unfold depthGain; omega
  have high : ↑(8*b^3 : Nat)+2 ≤ A+↑((b-1)*depthGain b) := by
    have := Nat.le_mul_of_pos_left (depthGain b) (by omega : 0 < b-1)
    unfold depthGain at *
    omega
  have cap := input_size hb' hK scale.symm
  have clock : b^v < b^(h+1) := by
    have := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : v ≤ h)
    exact Nat.lt_of_le_of_lt this (Nat.pow_lt_pow_succ hb')
  intro i x p start stable run low phase
  have initial := low (b^v) (by omega) clock
  exact Run.early (h := h) run band (hM h (by omega)) margin high hv (by omega)
    (hJ (h+2) (by omega)) stable phase (by omega) (by omega)

/-- FastPlacement §2 for arbitrary b ≥ 128, conditional only on the
two local upper estimates, with no restrictions on the cycle period. -/
theorem Band.local_exit {m α : Nat} (band : Band b A) (fac : b-1 = 2^α*m)
    (hm : m%2=1) (hK : denominator b ≤ K) (upper : Coarse b A) :
    ∃ T W, LocalExitLaw b m T W K A := by
  have hb := band.base
  exact upper.local_exit (by omega) fac hm
    (Nat.le_trans (denominator_large (by omega)) hK) (band.prompt hK)

/-- The smallest allowed coefficient here fits the common FastBand
upper price, despite the extra unit used for the strict passage. -/
def price (b : Nat) : Int := ↑(3*(b-1)/4+5 : Nat)

theorem choose (hb : 128 ≤ b) : Band b (price b) ∧ price b ≤ ↑(39*b/50+1 : Nat) := by
  unfold price
  exact ⟨⟨hb,by omega,by omega⟩,by omega⟩

end Classification.General.PreInner
