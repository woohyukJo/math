import Classification.General.PreObserveGap

/-! Use two leading clock digits and one leading position digit.
A counterexample at arbitrarily high orders would give a realized
line above the weak price. All clocks are absolute within the chart. -/
namespace Classification.General.PreObserve

open Mass Matched LinePortion LinePrice DigitBand

variable {R₀ : Nat}
variable {b k u v w P Q y : Nat} {A : Int} {allow : Int → Prop}

theorem time_scale (hb : 128 ≤ b) (ord : u < v) (cap : v ≤ b^2) (k : Nat) :
    cumulative (z b) b (k+2) (v*b^k)-cumulative (z b) b (k+2) (u*b^k) =
      time b u v*G b^k := by
  have pos : 0 < b := by omega
  rw [Nat.add_comm k 2,cumulative_refine (z b) pos cap,
    cumulative_refine (z b) pos (by omega : u ≤ b^2),← Nat.sub_mul]
  rfl

theorem gain_scale (hb : 128 ≤ b) (fit : w ≤ b) (entry : y ≤ w*b^(k+1)) :
    gain b w*G b^k ≤ cumulative (z b) b (k+2) (b^(k+2))-cumulative (z b) b (k+2) y := by
  have pos : 0 < b := by omega
  have cap : w*b^(k+1) ≤ b^(k+2) := by
    rw [Nat.pow_succ' (n:=k+1)]
    exact Nat.mul_le_mul_right _ fit
  have upper := cumulative_mono (valid hb) pos entry cap
  rw [DigitBand.digit (z b) pos fit] at upper
  rw [cumulative_top _ pos,gain,Nat.mul_comm (G b) _,Nat.mul_assoc,
    ← Nat.pow_succ' (n:=k),Nat.sub_mul,← Nat.pow_succ' (n:=k+1)]
  exact Nat.sub_le_sub_left upper _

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

def Exclusion (b : Nat) (A : Int) (allow : Int → Prop) (u v w k : Nat) : Prop :=
  ∀ {lo hi τ s : Nat} {x : Nat → Nat} {p : Int},
    PortionHit b A (b^(k+2)) lo hi x τ s → allow p → PortionPhase b A lo hi x p →
    u*b^k ≤ lo → hi ≤ v*b^k → x lo ≤ w*b^(k+1) → False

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

theorem eventual (hb : 128 ≤ b) (ord : u < v) (cap : v ≤ b^2) (fit : w ≤ b)
    (gap : 12*(v-u) < 11*(b-w))
    (rot : ∀ k, R₀ ≤ k → Rotates (b^k) allow)
    (price : Bound b (z b) A allow (rate b)) :
    ∃ N, ∀ k ≥ N, Exclusion b A allow u v w k := by
  obtain ⟨P,Q,pos,sharp,budget⟩ := cutoff hb ord cap fit gap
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
      let mass := cumulative (z b) b H
      let s := u*b^(H-2)
      let t := v*b^(H-2)
      P*(mass t-mass s) < Q*(mass (f t)-mass (f s)) := by
    have hit := (r n).hit
    dsimp only
    rw [Nat.add_sub_cancel,hit.record_start (r n).start,hit.record_end (r n).stop,
      time_scale hb ord cap]
    have gp : 0 < G b := geom_pos (valid hb) (by omega)
    have scaled := Nat.mul_lt_mul_of_pos_right budget (Nat.pow_pos (n:=(r n).k) gp)
    rw [Nat.mul_assoc,Nat.mul_assoc Q] at scaled
    exact Nat.lt_of_lt_of_le scaled (Nat.mul_le_mul_left _ (gain_scale hb fit (r n).height))
  obtain ⟨c,v',line,against⟩ := bernoulli_lines (P:=P) (Q:=Q) (level:=2)
    (by omega : 3 ≤ b) (valid hb) pos all (fun n => (r n).hit)
    (fun n => (r n).phase) rot ord cap (fun N => ⟨N,Nat.le_refl _,high N⟩)
  exact incompatible (by omega) (valid hb) (price c v' line) against sharp

end Classification.General.PreObserve
