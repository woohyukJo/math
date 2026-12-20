import ZeroCycle.Short.SeedCheck
import ZeroCycle.Short.GapCheck
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem fx5_eq (x : Nat) (h : x<b^5) : fx5 b x=R.F x := by
  have t := R.ds_eq (x/b) ((Nat.div_lt_iff_lt_mul R.pos).mpr (by rwa [Nat.pow_succ] at h))
  unfold fx5 F
  rw [R.s_div x,t]
  omega

theorem lowerF_ok {x y i : Nat} (p : R.EqD x i) (l : y≤x) (u : y≤b^5-8*D) :
    lowerF D b (upRound D y i)≤R.F x := by
  let m := i+D*(y+1)-y
  let z := upRound D y i
  have e : z=y+m%D := rfl
  have t := Nat.mod_lt m R.dPos
  have sz := R.squareLarge
  have := R.Blarge
  have := R.Llarge
  have := R.pow_mono (by decide : 4≤5)
  have h : z+4*D<b^5 := by omega
  have a : R.EqD z i := by
    have := Nat.le_mul_of_pos_left (y+1) R.dPos
    have w := Nat.div_add_mod m D
    have r : m+y=i+D*(y+1) := by unfold m;omega
    exact ⟨((y+1:Nat):Int)-(m/D:Nat),by rw [Int.mul_sub,← Int.natCast_mul,← Int.natCast_mul];omega⟩
  have f := p.trans a.symm
  have zx : z≤x := by
    by_cases q : x<z
    · have := f.symm.step (by omega);omega
    omega
  change lowerF D b z≤_
  unfold lowerF
  rw [R.fx5_eq _ (by omega),R.fx5_eq _ (by omega),R.fx5_eq _ (by omega),
      R.fx5_eq _ (by omega),R.fx5_eq _ (by omega)]
  have d : x=z ∨ x=z+D ∨ x=z+2*D ∨ x=z+3*D ∨ x=z+4*D ∨ z+5*D≤x := by
    obtain ⟨n,g⟩ := f
    have := R.dPos
    by_cases sm : n≤0
    · have := Int.mul_le_mul_of_nonneg_left sm (by omega : 0≤(D:Int));rw [Int.mul_zero] at this;omega
    by_cases big : 5≤n
    · have := Int.mul_le_mul_of_nonneg_left big (by omega : 0≤(D:Int));omega
    rcases (show n=1 ∨ n=2 ∨ n=3 ∨ n=4 by omega) with q|q|q|q <;> rw [q] at g <;> omega
  rcases d with q|q|q|q|q|q
  · rw [q];omega
  · rw [q];omega
  · rw [q];omega
  · rw [q];omega
  · rw [q];omega
  have := R.lowDigits 5 z (by omega)
  unfold F
  omega

def span := (if D=5 then 2 else 4)*R.B

structure Rising (y : Nat → Int) : Prop where
  low : ∀ i≤R.span, -2*(R.B:Int)-1≤y i
  phase : ∀ i<R.span, R.EqD (y (i+1)) i
  negative : ∀ i<R.span, y (i+1)<0 →
    y (i+1)+(D*(R.p₀+1):Nat)-2-R.s (-1-y (i+1)).toNat ≤ y i+R.s i
  positive : ∀ i<R.span, 0≤y (i+1) →
    y (i+1)+D-1+R.s (y (i+1)).toNat ≤ y i+R.s i

theorem limitPos {W D' t r i n a : Nat} {y z : Int} (w : 0<W) (p : 0≤y)
    (f : r≤y.toNat+t) (l : y+D'-1+t≤z+i) (h : 0≤z+W) :
    (↑((if W≤n then W+D'-1+r else min (W+D'-1+r) a)-i):Int)≤z+W := by
  split <;> omega

theorem limitNeg {W B' K t r i n a : Nat} {y z : Int} (p : y<0)
    (f : (-1-y).toNat+t≤r) (l : y+K-2-t≤z+i) (h : 0≤z+W) (w : W=B'+1)
    (s : n<W) :
    (↑((if W≤n then a else min a (B'+K-2-r))-i):Int)≤z+W := by
  rw [if_neg (by omega : ¬W≤n)]
  omega

set_option maxRecDepth 8192 in
theorem nextGap_ok {v : Nat → Int} (r : R.Rising v) {i n : Nat}
    (hi : i<R.span) (hn : (n:Int)≤v (i+1)+bias D) :
    (nextGap D i n:Int)≤v i+bias D := by
  have ph := r.phase _ hi
  have := R.low
  have := R.Blarge
  have := R.Llarge
  have := R.squareLarge
  have w : bias D=2*R.B+1 := by rw [bias,R.B_eq]
  have span : R.span≤4*R.B := by unfold span;split <;> omega
  have l := r.low i (by omega)
  unfold nextGap
  dsimp only
  rw [← R.base,R.ds_eq _ (by omega),R.B_eq]
  by_cases pos : 0≤v (i+1)
  · have g := r.positive _ hi pos
    rw [show v (i+1)=((v (i+1)).toNat:Int) by omega] at ph
    have t := R.lowerF_ok ph (Nat.le_trans (Nat.min_le_left (n-bias D) (b^5-8*D)) (by omega)) (Nat.min_le_right _ _)
    unfold F at t
    exact limitPos (by omega) pos t g (by omega)
  have t := r.negative _ hi (by omega)
  have d := r.low (i+1) hi
  have p : R.EqD (-1-v (i+1)).toNat (D-1-i%D:Nat) := by
    obtain ⟨a,h⟩ := ph
    obtain ⟨m,k⟩ := R.divPhase i
    have := Nat.mod_lt i R.dPos
    exact ⟨-a-m-1,by rw [Int.mul_sub,Int.mul_sub,Int.mul_neg,Int.mul_one];omega⟩
  have e := R.upper_ok p (by omega : (-1-v (i+1)).toNat≤2*R.B-n) (by omega)
  unfold F at e
  exact limitNeg (by omega : v (i+1)<0) e t (by omega) w (by omega)
end ZeroCycle.Short.Radix
