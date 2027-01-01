import Classification.General.DigitBand
import Classification.General.SiteTiming

/-! A strict digit mass inequality leaves room for a small error in each coordinate. Refine the digit grid once, before choosing the order of a physical path. -/
namespace Classification.General.Radix
namespace Timing

open Mass Mass.Slack DigitBand LinePrice LinePortion Matched

variable {b k j d t w u v N T W G X E P Q M : Nat}
  {A a c slope : Int} {z : Weight} {rate : Rate} {allow : Int → Prop}

def Strict (b : Nat) (z : Weight) (rate : Rate) (v w : Nat) :=
  rate.num*before z b v+rate.den*before z b w < rate.den*geom z b

def Refined (b : Nat) (z : Weight) (rate : Rate) (d t w : Nat) :=
  rate.num*cumulative z b d t + rate.den*cumulative z b d w < rate.den*(geom z b)^d

theorem room {r s y : Nat} (big : 0<y)
    (gap : r*T+s*W<s*G) (small : (r+s+1)*X≤y)
    (time : u≤T*y+X) (entry : v≤W*y+X) :
    r*u+s*v<s*(G*y) := by
  have mult := Nat.mul_le_mul_right y (show r*T+s*W+1≤s*G from gap)
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at mult
  have bound := Nat.add_le_add (Nat.mul_le_mul_left r time) (Nat.mul_le_mul_left s entry)
  rw [Nat.mul_add,Nat.mul_add s,← Nat.mul_assoc r T,← Nat.mul_assoc s W] at bound
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at small
  rw [← Nat.mul_assoc]
  by_cases eq : X=0
  · subst X;simp only [Nat.mul_zero] at bound;omega
  omega

theorem padded (hz : z.Valid) (hb : 0<b) (lt : j<b) (d : Nat) :
    j*b^d+1≤b^(d+1) ∧
    cumulative z b (d+1) (j*b^d+1)≤before z b j*(geom z b)^d+(peak z b)^(d+1) := by
  have fit : j*b^d<b^(d+1) := by
    rw [Nat.pow_succ']
    exact Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos hb)
  have add := cell_upper hz hb fit
  rw [DigitBand.digit z hb (Nat.le_of_lt lt)] at add
  exact ⟨fit,add⟩

theorem Strict.refine (gap : Strict b z rate v w) (hb : 3≤b) (hz : z.Valid)
    (time : v<b) (entry : w<b) :
    ∃ d, v*b^d+1≤b^(d+1) ∧ w*b^d+1≤b^(d+1) ∧
      Refined b z rate (d+1) (v*b^d+1) (w*b^d+1) := by
  have good := peak_lt hz (by omega : 1<b)
  have pos : 0<peak z b := Nat.pow_pos hz.qpos
  obtain ⟨d,size⟩ := decay pos good ((rate.num+rate.den+1)*peak z b)
  rw [Nat.mul_assoc,← Nat.pow_succ'] at size
  obtain ⟨left,x⟩ := padded hz (by omega) time d
  obtain ⟨right,y⟩ := padded hz (by omega) entry d
  refine ⟨d,left,right,?_⟩
  rw [Refined,show (geom z b)^(d+1)=geom z b*(geom z b)^d from Nat.pow_succ']
  exact room (Nat.pow_pos (geom_pos hz (by omega))) gap size x y
end Timing

end Classification.General.Radix
