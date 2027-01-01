import Classification.General.RadixRunStrip

/-! A decreasing spacing makes the second deficit smaller than the common power of two dividing its change. The resulting equality would repeat a representative. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

namespace Run
variable {P : Nat → Prop}

theorem separate (f : x≠y) (a : k∣D+x) (b : k∣D+y)
    (high : x<k) (low : y≤x+u) (small : u<k) : False := by
  rcases Nat.lt_trichotomy x y with l|same|r
  · have := Nat.le_of_dvd (by omega : 0<D+y-(D+x)) (Nat.dvd_sub b a);omega
  · exact f same
  have := Nat.le_of_dvd (by omega : 0<D+x-(D+y)) (Nat.dvd_sub a b);omega

theorem no_drop (hb : 60*(R*R)<D) (hr : 8≤R)
    (first : 2^d*x=D+y) (last : 2^s*y=D+z) (step : y≤x+2*R)
    (next : z≤y+2*R) (low : 2*y<D) (ne : y≠z) : d≤s := by
  apply Nat.le_of_not_gt;intro drop
  let k := 2^s
  have head : 2*(k*x)≤D+y := by
    have := Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0<2) drop)
    rw [Nat.pow_succ',Nat.mul_assoc,first] at this
    exact this
  have charge : D+2*z≤y+4*(k*R) := by
    have high := Nat.mul_le_mul_left k step
    rw [Nat.mul_add,Nat.mul_left_comm k 2] at high
    change k*y=D+z at last;omega
  have big : 7*R<k := by
    apply Nat.lt_of_not_ge;intro bad
    have bound := Nat.mul_le_mul_right R bad
    rw [Nat.mul_assoc 7] at bound;omega
  have small : y<k := by
    apply Nat.lt_of_not_ge;intro bad
    have a := Nat.mul_le_mul_left k (by omega : 7*R≤y)
    rw [Nat.mul_left_comm k 7] at a
    have := Nat.mul_le_mul_right y (by omega : 8≤k)
    have := Nat.mul_le_mul_right R (by omega : 2≤k)
    change k*y=D+z at last;omega
  apply separate ne (k:=k) (D:=D) _ _ small next (by omega)
  · rw [← first]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ (Nat.le_of_lt drop)) _
  rw [← last];exact Nat.dvd_mul_right _ _

theorem exp (late : 5≤d) : 4*d<2^d := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le late
  clear late
  induction t with
  | zero => decide
  | succ t ih => rw [show 5+t.succ=5+t+1 by omega,Nat.pow_succ];omega

theorem not_long (hb : D≤2^R) (hr : 8≤R)
    (first : 2^d*x=D+y) (last : 2^s*y=D+z) (ord : d≤s)
    (next : z≤y+2*R) (top : z<D) (ne : y≠z) : d≤R/2 := by
  apply Nat.le_of_not_gt;intro large
  have limit := Nat.pow_le_pow_right (by decide : 0<2) (show R+1≤s+d by omega)
  rw [Nat.pow_succ,Nat.pow_add] at limit
  have h : y<2^d := Nat.lt_of_mul_lt_mul_left (by omega : 2^s*y<2^s*2^d)
  have := exp (by omega : 5≤d)
  apply separate ne (k:=2^d) (D:=D) _ _ h next (by omega)
  · rw [← first];exact Nat.dvd_mul_right _ _
  rw [← last]
  exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ ord) _

theorem Context.ordered (a : Context c G S E R) (first : Step c S E i d)
    (second : Step c S E (i+d) s) : d≤s ∧ d≤R/2 := by
  obtain ⟨eq,fwd,_⟩ := a.move first
  obtain ⟨last,bound,ne⟩ := a.move second
  have := a.length first.gap
  have := a.length second.gap
  have := (a.last first).2
  have := c.bounds (i+d+s)
  have := a.base
  have low : 2*defect b (c.atIndex (i+d))<b-1 := by unfold defect;omega
  have top : defect b (c.atIndex (i+d+s))<b-1 := by unfold defect;omega
  have next : defect b (c.atIndex (i+d+s))≤defect b (c.atIndex (i+d))+2*R := by omega
  have same := no_drop a.big a.wide.1 eq last (by omega) next low ne
  exact ⟨same,not_long a.radix a.wide.1 eq last same next top ne⟩
end Run

end Classification.General.Radix
