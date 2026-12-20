import Ternary.Embedding
namespace Ternary

def width (h : Nat) := 3^h * 3^h

theorem driftEntry {h x : Nat} (hh : 12 ≤ h) (hx : x ≤ 2*width h) :
    ∃ y ≤ 3^h+2*h, Reaches (drift h) x (2*width h+y) := by
  have ha := linear h (by omega)
  apply entry (Or.inl (by unfold drift; omega)) hx
  intro i hi
  have hd := s_le_of_lt_pow (h+h+1) i (by
    rw [Nat.pow_succ,Nat.pow_add]
    unfold width at hi
    omega)
  unfold drift
  omega

/-- Positive and negative branches at the start of the third block. -/
def firstUpdate (h : Nat) (y : Int) :=
  if 0 ≤ y then y+s y.toNat-2*h else y+2*h-1-s (-1-y).toNat

theorem firstStep (h : Nat) (hh : 12 ≤ h)
    (y : Int) (hl : -(3^h : Nat) ≤ y) (hu : y < (3^h : Nat)) :
    T (drift h) (point h (3^h) y) = point h (3^h-1) (firstUpdate h y) := by
  have ha := linear h (by omega)
  have h3 : s 3 = 1 := (s_mul_three 1).trans (small 1 (by decide))
  have h4 : s 4 = 2 := by
    change s (3*1+1) = 2
    rw [s_mul_three_add_one,small 1 (by decide)]
  have hp : 4*3^h*3^h = (3*3^h+(3^h-1))*3^h+3^h := by
    conv => lhs; rw [show 4*3^h = 3*3^h+(3^h-1)+1 by omega,Nat.succ_mul]
  unfold T point drift firstUpdate
  rw [Nat.sub_self,Nat.add_zero,show 3^h-(3^h-1)=1 by omega,Nat.succ_mul (4*3^h)]
  split
  · rw [show ((4*3^h*3^h : Nat)+y).toNat = 4*3^h*3^h+y.toNat by omega,
        s_prefix _ h _ (by omega),show s (4*3^h) = 2 by simpa [s_zero,h4] using s_prefix 4 h 0 (by omega)]
    omega
  · let w := (-1-y).toNat
    have hw : w < 3^h := by unfold w; omega
    have hc := s_compl h w hw
    have h0 := s_compl h 0 (by omega)
    rw [s_zero,Nat.sub_zero] at h0
    rw [show ((4*3^h*3^h : Nat)+y).toNat = (3*3^h+(3^h-1))*3^h+(3^h-1-w)
        by unfold w; omega,s_prefix _ h _ (by omega),s_prefix 3 h _ (by omega),h3]
    unfold w at *
    omega

/-- A bounded signed trajectory in the final block is a physical trajectory. -/
theorem realize (h : Nat) (hh : 12 ≤ h) (a n : Nat) (hn : a+n < 3^h) (z : Int)
    (hvalid : ∀ i, a < i → i ≤ a+n →
      let y := run (2*h) 1 i (a+n-i) z;
      -(3^h : Nat) ≤ y ∧ y < (3^h : Nat)) :
    Reaches (drift h) (point h (a+n) z) (point h a (run (2*h) 1 a n z)) := by
  induction n generalizing z with
  | zero => exact reaches_refl _ _
  | succ n ih =>
    rw [← Nat.add_assoc] at hn hvalid ⊢
    have b := hvalid (a+n+1) (by omega) (by omega)
    simp only [Nat.sub_self,run] at b
    have step := rowStep h (a+n) hh hn z b.1 b.2
    rw [run]
    refine reaches_trans (y := point h (a+n) (update (2*h) 1 (a+n) z))
      ⟨1,step⟩ (ih (by omega) _ ?_)
    intro i hi hi'
    have g := hvalid i hi (by omega)
    rw [show a+n+1-i=a+n-i+1 by omega,run,Nat.add_sub_of_le hi'] at g
    exact g

/-- The band at the end of the active block. A looser polynomial bound
    avoids introducing the ternary length function. -/
def Band (h : Nat) (y : Int) :=
  -(3^h : Nat) ≤ y ∧ y < (3^h : Nat) ∧
  -1-((18*h : Nat)^3 : Nat) ≤ y ∧ 2*y ≤ 5*h

def ThroughActive (h : Nat) :=
  ∀ u ≤ 3^h+2*h, ∃ y, Band h y ∧
    Reaches (drift h) (2*width h+u) (point h (3^h) y)

def LastBounds (h : Nat) :=
  ∀ y, Band h y → ∀ i, U (2*h) ≤ i → i ≤ 3^h-1 →
    Within (2*h) (run (2*h) 1 i (3^h-1-i) (firstUpdate h y))

theorem powStrict {a b : Nat} (h : a < b) : 3^a < 3^b := by
  have hle : 3^(a+1) ≤ 3^b := Nat.pow_le_pow_right (by decide) h
  rw [Nat.pow_succ] at hle
  have := grows a
  omega

theorem arrive {h : Nat} (hh : 12 ≤ h) (first : ThroughActive h) (last : LastBounds h) :
    Arrival h := by
  intro x hx
  obtain ⟨u,hu,hr⟩ := driftEntry (h := h) hh hx
  obtain ⟨y,hy,hs⟩ := first u hu
  have ht : Reaches (drift h) (point h (3^h) y)
      (point h (3^h-1) (firstUpdate h y)) := ⟨1,firstStep h hh y hy.1 hy.2.1⟩
  have ha : U (2*h) ≤ 3^h-1 := by
    have hp : U (2*h) < 3^h := powStrict (by omega)
    omega
  have hw : W (2*h) < 3^h := powStrict (by omega)
  have hl := last y hy
  refine ⟨_,hl (U (2*h)) (by omega) ha, reaches_trans hr (reaches_trans hs (reaches_trans ht ?_))⟩
  have hp := realize h hh (U (2*h)) (3^h-1-U (2*h)) (by omega) (firstUpdate h y)
  rw [Nat.add_sub_of_le ha] at hp
  apply hp
  intro i hi hi'
  have b := hl i (by omega) hi'
  unfold Within at b
  dsimp only
  omega

end Ternary
