import Classification.General.RadixTimingRoom

/-! An arbitrary strict grid inequality excludes all sufficiently high exact portions, using the realized-line theorem at that fixed grid depth. -/
namespace Classification.General.Radix
namespace Timing

open Mass Mass.Slack DigitBand LinePrice LinePortion Matched

variable {b k j d t w u v N T W G X E P Q M : Nat}
  {A a c slope : Int} {z : Weight} {rate : Rate} {allow : Int → Prop}

private theorem strict_rate (hb : 2 ≤ b) (hz : z.Valid)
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

private structure Trial (b d v w : Nat) (A : Int) (allow : Int → Prop) where
  k : Nat
  l : Nat
  h : Nat
  lead : Nat
  excess : Nat
  x : Nat → Nat
  hit : PortionHit b A (b^(d+k)) l h x lead excess
  phase : ∃ p, allow p ∧ PortionPhase b A l h x p
  time : h≤v*b^k
  height : x l≤w*b^k

def Exclude (b : Nat) (A : Int) (allow : Int → Prop) (d v w k : Nat) :=
  ∀ {l h τ e : Nat} {x : Nat → Nat} {p : Int},
    PortionHit b A (b^(d+k)) l h x τ e → allow p → PortionPhase b A l h x p →
    x l≤w*b^k → v*b^k<h

theorem Refined.exclude (gap : Refined b z rate d v w) (hb : 3≤b) (hz : z.Valid)
    (pos : 0<v) (time : v≤b^d) (height : w≤b^d)
    (rotate : ∀ k, N≤k → Rotates (b^k) allow) (price : Bound b z A allow rate) :
    ∃ K, ∀ k≥K, Exclude b A allow d v w k := by
  let cost := cumulative z b d v
  let gain := (geom z b)^d-cumulative z b d w
  let P := rate.num+gain
  let Q := rate.den+cost
  have debit : rate.num*cost<rate.den*gain := by
    unfold gain cost
    rw [Nat.mul_sub]
    unfold Refined at gap;omega
  have sharp : rate.num*Q<rate.den*P := by
    unfold Q P
    rw [Nat.mul_add,Nat.mul_add rate.den,Nat.mul_comm rate.den rate.num];omega
  have hP : 0<P := by by_cases eq : P=0;rw [eq,Nat.mul_zero] at sharp;omega;omega
  have profit : P*cost<Q*gain := by
    unfold P Q
    rw [Nat.add_mul,Nat.add_mul rate.den,Nat.mul_comm cost gain];omega
  apply Classical.byContradiction;intro fail
  have many (n : Nat) : ∃ r : Trial b d v w A allow, n≤r.k := by
    apply Classical.byContradiction;intro bad
    apply fail
    refine ⟨n,?_⟩
    intro k hk l h τ e x p hit ok ph init
    exact Nat.lt_of_not_ge fun le => bad ⟨⟨k,l,h,τ,e,x,hit,⟨p,ok,ph⟩,le,init⟩,hk⟩
  obtain ⟨r,deep⟩ := Classical.axiomOfChoice many
  have large (k : Nat) : ∃ M, ∀ n≥M, k≤d+(r n).k :=
    ⟨k,fun n hn => by have := deep n;omega⟩
  have high (n : Nat) :
      let H := d+(r n).k
      let f := portionRecord (b^H) (r n).l (r n).h (r n).x
      let mass := cumulative z b H
      let s := 0*b^(H-d)
      let t := v*b^(H-d)
      P*(mass t-mass s)<Q*(mass (f t)-mass (f s)) := by
    have hp : 0<b := by omega
    have hit := (r n).hit
    have less := cumulative_mono (d:=d+(r n).k) hz hp (r n).height
      (by rw [Nat.pow_add];exact Nat.mul_le_mul_right _ height)
    rw [cumulative_refine _ hp height] at less
    have scalar := Nat.mul_lt_mul_of_pos_right profit
      (Nat.pow_pos (geom_pos hz hp) (n:=(r n).k))
    rw [Nat.mul_assoc,Nat.mul_assoc Q] at scalar
    unfold gain cost at scalar
    rw [Nat.sub_mul] at scalar
    dsimp only
    rw [Nat.add_sub_cancel_left,Nat.zero_mul,hit.record_start (Nat.zero_le _),
      hit.record_end (r n).time,cumulative_zero,Nat.sub_zero,cumulative_refine _ hp time,
      cumulative_top _ hp,Nat.pow_add]
    exact Nat.lt_of_lt_of_le scalar (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left less _))
  obtain ⟨c,v',line,against⟩ := bernoulli_lines (P:=P) (Q:=Q) (level:=d)
    hb hz hP large (fun n => (r n).hit) (fun n => (r n).phase) rotate pos time
    (fun n => ⟨n,Nat.le_refl _,high n⟩)
  exact strict_rate (by omega) hz (price c v' line) against sharp
end Timing

end Classification.General.Radix
