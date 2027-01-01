import Classification.General.RadixRunOrder

/-! Two different powers-of-two products cannot lie this close to the modulus when the factors are small. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

namespace Run
variable {P : Nat → Prop}

theorem far (base : 60*(R*R)<D) (wide : 8≤R) (small : x≤6*R+2)
    (h : D≤k*x+3) : 8*R+2<k := by
  apply Nat.lt_of_not_ge;intro narrow
  have eq := Nat.mul_le_mul narrow small
  rw [Nat.mul_add (8*R+2),Nat.add_mul,Nat.mul_mul_mul_comm 8 R 6 R] at eq
  have := Nat.mul_le_mul_right R wide;omega

theorem no_third (base : 60*(R*R)<D) (wide : 8≤R)
    (xlow : x≤4*R+2) (ylow : y≤6*R+2)
    (eq : 2^s*x=D+y) (le : D≤2^r*y+3) (hi : 2^r*y≤D+8*R+2)
    (ne : 2^r*y≠D+y) : False := by
  have s1 := far base wide (by omega : x≤6*R+2) (by omega : D≤2^s*x+3)
  have r1 := far base wide ylow le
  let k := 2^min s r
  have kl : 8*R+2<k := by
    unfold k
    rcases Nat.le_total s r with h|h
    · rwa [Nat.min_eq_left h]
    rwa [Nat.min_eq_right h]
  have dv : k∣D+y := by
    rw [← eq];exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ (Nat.min_le_left s r)) _
  have dv' : k∣2^r*y :=
    Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ (Nat.min_le_right s r)) _
  rcases Nat.lt_or_gt_of_ne ne with h|h
  · have := Nat.le_of_dvd (by omega : 0<D+y-2^r*y) (Nat.dvd_sub dv dv');omega
  have := Nat.le_of_dvd (by omega : 0<2^r*y-(D+y)) (Nat.dvd_sub dv' dv);omega

theorem Context.stop (a : Context c G S E R) (first : Step c S E i s)
    (tiny : defect b (c.atIndex i)≤4*R+2) : E≤i+s+R := by
  obtain ⟨r,long,le,gap⟩ := (a.last first).next a.radix
  apply Nat.le_of_not_gt;intro more
  obtain ⟨eq,step,_⟩ := a.move first
  have := a.length first.gap
  have small : defect b (c.atIndex (i+s))≤6*R+2 := by omega
  have := first.left
  by_cases low : c.atIndex (i+s+r)≤3
  · have cost := gap.cost
    have := c.bounds (i+s+r)
    apply no_third a.big a.wide.1 tiny small eq (r:=r-1) <;> unfold defect at * <;> omega
  obtain ⟨last,top,ne⟩ := a.move (show Step c S E (i+s) r from
    ⟨by omega,by omega,gap,long,by omega⟩)
  exact no_third a.big a.wide.1 tiny small eq (r:=r) (by omega) (by omega) (by omega)
end Run

end Classification.General.Radix
