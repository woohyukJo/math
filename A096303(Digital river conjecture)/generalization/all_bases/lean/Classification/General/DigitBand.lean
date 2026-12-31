import Classification.General.BernoulliLines
import Classification.General.GridContinuity

/-!
A two-cut form of the mass argument. A first passage from the first
w digit cells, with an affine allowance at the input, is impossible
between clocks u and v if the available mass is strictly insufficient.
The weight and the digit cutoffs are fixed before choosing the order.
-/
namespace Classification.General.DigitBand
open Mass LinePortion LinePrice

variable {b k u v w K i P Q A B G R L y h : Nat} {z : Weight}
  {c a slope : Int} {allow : Int → Prop} {rate : Rate}

def Bound (b : Nat) (z : Weight) (a : Int) (allow : Int → Prop) (rate : Rate) :=
  ∀ c v, Realizes b c v allow → (lineRate b z a c v).LE rate

def Gap (b : Nat) (z : Weight) (rate : Rate) (u v w : Nat) :=
  rate.num*(before z b v-before z b u) < rate.den*(geom z b-before z b w)

def Excludes (b : Nat) (a : Int) (allow : Int → Prop) (u v w K k : Nat) :=
  ∀ {lo hi τ s : Nat} {x : Nat → Nat} {p : Int},
    PortionHit b a (b^(k+1)) lo hi x τ s → allow p → PortionPhase b a lo hi x p →
    u*b^k ≤ lo → hi ≤ v*b^k → x lo ≤ w*b^k + K*(k+1) → False

theorem digit (z : Weight) (hb : 0 < b) (hi : i ≤ b) (k : Nat) :
    cumulative z b (k+1) (i*b^k) = before z b i * (geom z b)^k := by
  rw [Nat.add_comm k, cumulative_refine z hb (by rwa [Nat.pow_one] : i ≤ b^1),
    cumulative_first]

private theorem spare (gap : P*A < Q*(G-B)) (pos : 0 < R)
    (tiny : (Q*G+1)*(y-B*R) ≤ G*R) :
    P*(A*R) < Q*(G*R-y) := by
  have room : Q*(y-B*R) < R := by
    have ok := Nat.succ_mul (Q*G) (y-B*R)
    rw [ok,Nat.mul_comm Q G, Nat.mul_assoc] at tiny
    by_cases none : y-B*R = 0
    · rw [none,Nat.mul_zero]; exact pos
    exact Nat.lt_of_mul_lt_mul_left (a:=G) (by omega)
  have enough := Nat.mul_le_mul_right R gap
  rw [Nat.succ_mul,Nat.mul_assoc,Nat.mul_assoc Q,Nat.sub_mul] at enough
  have excess := Nat.mul_le_mul_left Q
    (show G*R-B*R ≤ G*R-y+(y-B*R) by omega)
  rw [Nat.mul_add] at excess
  omega

theorem affine_small (hb : 2 ≤ b) (hz : z.Valid) (hw : w ≤ b) (Q K : Nat) :
    ∃ N, ∀ k ≥ N, ∀ x ≤ b^(k+1), x ≤ w*b^k + K*(k+1) →
      (Q*geom z b+1)*(cumulative z b (k+1) x-before z b w * (geom z b)^k) ≤
        geom z b * (geom z b)^k := by
  obtain ⟨d,ctl⟩ := GridContinuity.forward hb hz (Q*geom z b+1)
  obtain ⟨n,limit⟩ := affine_pow hb K (K*d)
  refine ⟨n+d,?_⟩
  intro k large x bound entry
  rw [← digit z (by omega) hw,← Nat.pow_succ']
  by_cases early : x ≤ w*b^k
  · have ok : w*b^k ≤ b^(k+1) := by rw [Nat.pow_succ']; exact Nat.mul_le_mul_right _ hw
    have := cumulative_mono hz (by omega : 0 < b) early ok
    rw [Nat.sub_eq_zero_of_le this,Nat.mul_zero]
    exact Nat.zero_le _
  have small := limit (k+1-d) (by omega)
  rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : d ≤ k+1)] at small
  exact ctl _ (by omega) _ _ (by omega) bound (by omega)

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

private structure Trial (b u v w K : Nat) (a : Int) (allow : Int → Prop) where
  k : Nat
  l : Nat
  h : Nat
  lead : Nat
  excess : Nat
  x : Nat → Nat
  hit : PortionHit b a (b^(k+1)) l h x lead excess
  phase : ∃ p, allow p ∧ PortionPhase b a l h x p
  start : u*b^k ≤ l
  stop : h ≤ v*b^k
  height : x l ≤ w*b^k+K*(k+1)

theorem eventual (hb : 3 ≤ b) (hz : z.Valid) (hu : u < v) (hv : v ≤ b)
    (hw : w ≤ b) (rot : ∀ k, 8 ≤ k → Matched.Rotates (b^k) allow)
    (price : Bound b z a allow rate) (strict : Gap b z rate u v w) (K : Nat) :
    ∃ N, ∀ k ≥ N, Excludes b a allow u v w K k := by
  let time := before z b v - before z b u
  let gain := geom z b - before z b w
  let P := rate.num+gain
  let Q := rate.den+time
  change rate.num*time < rate.den*gain at strict
  have sharp : rate.num*Q < rate.den*P := by
    unfold Q P
    rw [Nat.mul_add,Nat.mul_add rate.den,Nat.mul_comm rate.den rate.num]
    omega
  have hP : 0 < P := by
    by_cases eq : P = 0
    · rw [eq,Nat.mul_zero] at sharp; omega
    omega
  have gap : P*time < Q*gain := by
    unfold P Q
    rw [Nat.add_mul,Nat.add_mul rate.den,Nat.mul_comm time gain]
    omega
  obtain ⟨B,fit⟩ := affine_small (by omega : 2 ≤ b) hz hw Q K
  apply Classical.byContradiction
  intro fails
  have many (n : Nat) : ∃ r : Trial b u v w K a allow, n+B ≤ r.k := by
    apply Classical.byContradiction
    intro none
    apply fails
    refine ⟨n+B,?_⟩
    intro k hk l h lead excess x p hit ok phase start stop height
    exact none ⟨⟨k,l,h,lead,excess,x,hit,⟨p,ok,phase⟩,start,stop,height⟩,hk⟩
  obtain ⟨r,deep⟩ := Classical.axiomOfChoice many
  have all (k : Nat) : ∃ N, ∀ n ≥ N, k ≤ (r n).k+1 :=
    ⟨k,fun n hn => by have := deep n; omega⟩
  have high (n : Nat) :
      let H := (r n).k+1
      let f := portionRecord (b^H) (r n).l (r n).h (r n).x
      let mass := cumulative z b H
      let s := u*b^(H-1)
      let t := v*b^(H-1)
      P*(mass t-mass s) < Q*(mass (f t)-mass (f s)) := by
    have hp : 0 < b := by omega
    have hit := (r n).hit
    have bot := hit.below _ (Nat.le_refl _) hit.nonempty
    have tiny := fit _ (Nat.le_trans (Nat.le_add_left B n) (deep n)) _
      (Nat.le_of_lt bot) (r n).height
    dsimp only
    rw [Nat.add_sub_cancel,hit.record_start (r n).start,hit.record_end (r n).stop,
      cumulative_top z hp, Nat.pow_succ', digit z hp hv,digit z hp (by omega : u ≤ b),
      ← Nat.sub_mul]
    exact spare gap (Nat.pow_pos (geom_pos hz hp)) tiny
  obtain ⟨c,v',line,against⟩ := bernoulli_lines (P:=P) (Q:=Q) (level:=1) hb hz hP
    all (fun n => (r n).hit) (fun n => (r n).phase) rot hu (by rwa [Nat.pow_one])
    (fun N => ⟨N,Nat.le_refl _,high N⟩)
  exact strict_rate (by omega) hz (price c v' line) against sharp

end Classification.General.DigitBand
