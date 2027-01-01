import Classification.General.PreLongPrice

/-! An exact clock-mass test on the weak two-digit grid. -/
namespace Classification.General.PreLong

open Mass PreObserve Matched LinePortion LinePrice DigitBand
variable {b k u v w P Q : Nat} {A : Int} {allow : Int → Prop}

private theorem one {z : Weight} (hb : 2 ≤ b) (hz : z.Valid) (hw : w ≤ b) :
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

theorem exact_exclusion (hb : 128 ≤ b) (ord : u < v) (cap : v ≤ b^2) (fit : w ≤ b)
    (gap : G b*time b u v < T b*gain b w)
    (rot : ∀ k, 8 ≤ k → Rotates (b^k) allow)
    (price : Bound b (z b) A allow (rate b)) :
    ∃ N, ∀ k ≥ N, Exclusion b A allow u v w k := by
  let P := G b+gain b w
  let Q := T b+time b u v
  have pos : 0 < P := Nat.lt_of_lt_of_le (geom_pos (valid hb) (by omega : 0 < b))
    (Nat.le_add_right _ _)
  have sharp : G b*Q < T b*P := by
    unfold P Q
    rw [Nat.mul_add,Nat.mul_add (T b),Nat.mul_comm (G b) (T b)]
    omega
  have budget : P*time b u v < Q*gain b w := by
    unfold P Q
    rw [Nat.add_mul,Nat.add_mul (T b),Nat.mul_comm (gain b w) (time b u v)]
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

variable {g i K : Nat} {c : Int}

theorem exclusion (src : PreShort.Input b g K c allow)
    (hi : 1 ≤ i) (upper : i+2 ≤ span g c) :
    ∃ N, ∀ k ≥ N, Exclusion b (coefficient g i-4) allow 0
      (delay (span g c) i) (4+budget b i) k := by
  have hb := src.base
  have span' := src.span
  have cheap := src.high
  have le : span g c ≤ 3*b/5 := by unfold span; omega
  have big := Nat.mul_le_mul_right b hb
  rw [← Nat.pow_two b] at big
  have key := price hb src.top le hi upper
  let u := delay (span g c) i
  have small : u ≤ b := by unfold u delay; omega
  have hp := Nat.mul_pos (geom_pos (valid hb) (by omega : 0 < b))
    (Nat.pow_pos (n := b-1) (valid hb).qpos)
  have gap : G b*time b 0 u < T b*gain b (4+budget b i) := by
    rw [time,cumulative_zero,Nat.sub_zero,one (by omega) (valid hb) small,gain,
      ← Nat.mul_assoc,← Nat.mul_assoc,Nat.mul_comm (T b) (G b)]
    apply Nat.mul_lt_mul_of_pos_left _ hp
    change before (z b) b u + _ < _ at key
    omega
  exact exact_exclusion hb (by unfold delay; omega) (by omega)
    (by unfold budget; omega) gap src.rot
    (line_bound hb (by omega : (g:Int)-c ≤ ↑b) (by omega)
      (by unfold coefficient; omega) src.peak src.speed)

theorem early (src : PreShort.Input b g K c allow) :
    ∃ N, ∀ k ≥ N, ∀ i, 1 ≤ i → i+2 ≤ span g c →
      Exclusion b (coefficient g i-4) allow 0 (delay (span g c) i) (4+budget b i) k := by
  let J := span g c-2
  have each (i : Fin J) := exclusion src (i := i.val+1) (by omega)
    (by have := i.isLt; unfold J at *; omega)
  obtain ⟨N,valid⟩ := Classical.axiomOfChoice each
  obtain ⟨M,hM⟩ := fin_bound N
  refine ⟨M,?_⟩
  intro k hk i hi upper lo t lead excess x p hit
  let e : Fin J := ⟨i-1,by unfold J; omega⟩
  obtain ⟨_,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact valid e k (Nat.le_trans (hM e) hk) hit

end Classification.General.PreLong
