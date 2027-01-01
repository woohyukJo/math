import Classification.General.PreObserveBand

/-! An exact two-digit exclusion at an arbitrary Bernoulli weight and rational line bound. Both clock cuts use the leading digit of the comparison word. -/
namespace Classification.General.PreLong.Grid
open Mass Matched LinePortion LinePrice DigitBand
variable {b k u v w P Q y : Nat} {A : Int} {allow : Int → Prop} {z : Weight} {R : Rate}

def time (z : Weight) (b u v : Nat) := cumulative z b 2 v-cumulative z b 2 u
def gain (z : Weight) (b w : Nat) := geom z b*(geom z b-before z b w)

theorem time_scale (hb : 128 ≤ b) (_hz : z.Valid) (ord : u < v) (cap : v ≤ b^2) (k : Nat) :
    cumulative z b (k+2) (v*b^k)-cumulative z b (k+2) (u*b^k) =
      time z b u v*(geom z b)^k := by
  have pos : 0 < b := by omega
  rw [Nat.add_comm k 2,cumulative_refine z pos cap,
    cumulative_refine z pos (by omega : u ≤ b^2),← Nat.sub_mul]
  rfl

theorem gain_scale (hb : 128 ≤ b) (hz : z.Valid) (fit : w ≤ b) (entry : y ≤ w*b^(k+1)) :
    gain z b w*(geom z b)^k ≤ cumulative z b (k+2) (b^(k+2))-cumulative z b (k+2) y := by
  have pos : 0 < b := by omega
  have cap : w*b^(k+1) ≤ b^(k+2) := by
    rw [Nat.pow_succ' (n:=k+1)]
    exact Nat.mul_le_mul_right _ fit
  have upper := cumulative_mono hz pos entry cap
  rw [DigitBand.digit z pos fit] at upper
  rw [cumulative_top _ pos,gain,Nat.mul_comm ((geom z b)) _,Nat.mul_assoc,
    ← Nat.pow_succ' (n:=k),Nat.sub_mul,← Nat.pow_succ' (n:=k+1)]
  exact Nat.sub_le_sub_left upper _


theorem one {z : Weight} (hb : 2 ≤ b) (hz : z.Valid) (hw : w ≤ b) :
    cumulative z b 2 w = z.q^(b-1)*before z b w := by
  rcases Nat.eq_or_lt_of_le hw with e|lt
  · rw [e]
    have h := cumulative_refine z (by omega : 0 < b)
      (by rw [Nat.pow_one]; omega : 1 ≤ b^1) 1
    rw [Nat.one_mul,Nat.pow_one,Nat.pow_one,cumulative_first] at h
    rw [before_succ hz (by omega : 0 < b),before_zero,Nat.zero_add] at h
    simp only [Mass.digit,scaled,Nat.pow_zero,Nat.one_mul,Nat.sub_zero] at h
    rw [before_all]
    exact h
  rw [cumulative,Nat.pow_one,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt,before_zero,Nat.zero_mul,
    Nat.zero_add,cumulative_first]
  simp only [Mass.digit,scaled,Nat.pow_zero,Nat.one_mul,Nat.sub_zero]

private theorem incompatible {a c slope : Int} {rate : Rate} {z : Weight} (hb : 2 ≤ b) (hz : z.Valid)
    (low : (lineRate b z a c slope).LE rate)
    (test : P*(lineRate b z a c slope).den ≤ Q*(lineRate b z a c slope).num)
    (sharp : rate.num*Q < rate.den*P) : False := by
  have pos : 0 < (lineRate b z a c slope).den :=
    ((Rate.Positive.pow (x:=⟨geom z b,z.q^(b-1)⟩)
      ⟨geom_pos hz (by omega),Nat.pow_pos hz.qpos⟩ _).mul ((weight_pos hz).pow _)).2
  have a₁ := Nat.mul_le_mul_left rate.den test
  have a₂ := Nat.mul_le_mul_left Q low
  have a₃ := Nat.mul_lt_mul_of_pos_right sharp pos
  rw [← Nat.mul_assoc,Nat.mul_left_comm rate.den Q] at a₁
  rw [Nat.mul_comm _ rate.den,← Nat.mul_assoc Q rate.num,Nat.mul_comm Q rate.num] at a₂
  omega

private structure Trial (b u v w : Nat) (A : Int) (allow : Int → Prop) where
  k : Nat
  l : Nat
  h : Nat
  lead : Nat
  excess : Nat
  x : Nat → Nat
  hit : PortionHit b A (b^(k+2)) l h x lead excess
  phase : ∃ p, allow p ∧ PortionPhase b A l h x p
  start : u*b^k ≤ l
  stop : h ≤ v*b^k
  height : x l ≤ w*b^(k+1)


theorem exclusion (hb : 128 ≤ b) (hz : z.Valid)
    (ord : u < v) (cap : v ≤ b^2) (fit : w ≤ b)
    (gap : R.num*time z b u v < R.den*gain z b w)
    (rot : ∀ k, 8 ≤ k → Rotates (b^k) allow)
    (price : Bound b z A allow R) :
    ∃ N, ∀ k ≥ N, PreObserve.Exclusion b A allow u v w k := by
  let P := R.num+gain z b w
  let Q := R.den+time z b u v
  have sharp : R.num*Q < R.den*P := by
    unfold P Q
    rw [Nat.mul_add,Nat.mul_add R.den,Nat.mul_comm R.num R.den]
    omega
  have pos : 0<P := by
    by_cases e : P=0
    · rw [e,Nat.mul_zero] at sharp;omega
    omega
  have budget : P*time z b u v < Q*gain z b w := by
    unfold P Q
    rw [Nat.add_mul,Nat.add_mul R.den,Nat.mul_comm (gain z b w) (time z b u v)]
    omega
  apply Classical.byContradiction
  intro fails
  have many (n : Nat) : ∃ t : Trial b u v w A allow, n ≤ t.k := by
    apply Classical.byContradiction
    intro none
    apply fails
    refine ⟨n,?_⟩
    intro k hk l h lead excess x p hit ok phase start stop height
    exact none ⟨⟨k,l,h,lead,excess,x,hit,⟨p,ok,phase⟩,start,stop,height⟩,hk⟩
  obtain ⟨r,deep⟩ := Classical.axiomOfChoice many
  have all (k : Nat) : ∃ N, ∀ n ≥ N, k ≤ (r n).k+2 :=
    ⟨k,fun n hn => by have := deep n; omega⟩
  have high (n : Nat) :
      let H := (r n).k+2
      let f := portionRecord (b^H) (r n).l (r n).h (r n).x
      let mass := cumulative z b H
      let s := u*b^(H-2)
      let t := v*b^(H-2)
      P*(mass t-mass s) < Q*(mass (f t)-mass (f s)) := by
    have hit := (r n).hit
    dsimp only
    rw [Nat.add_sub_cancel,hit.record_start (r n).start,hit.record_end (r n).stop,
      time_scale hb hz ord cap]
    have gp : 0 < geom z b := geom_pos hz (by omega)
    have scaled := Nat.mul_lt_mul_of_pos_right budget (Nat.pow_pos (n:=(r n).k) gp)
    rw [Nat.mul_assoc,Nat.mul_assoc Q] at scaled
    exact Nat.lt_of_lt_of_le scaled (Nat.mul_le_mul_left _ (gain_scale hb hz fit (r n).height))
  obtain ⟨c,v',line,against⟩ := bernoulli_lines (P:=P) (Q:=Q) (level:=2)
    (by omega : 3 ≤ b) hz pos all (fun n => (r n).hit)
    (fun n => (r n).phase) rot ord cap (fun N => ⟨N,Nat.le_refl _,high N⟩)
  exact incompatible (by omega) hz (price c v' line) against sharp

end Classification.General.PreLong.Grid
