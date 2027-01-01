import Classification.General.PreInnerPrompt
import Classification.General.WideMove

/-!
Use the existing Bernoulli line selection theorem for two-digit clock
cuts and a one-digit initial spatial cutoff. The polynomial allowance
is absorbed by continuity in the digit grid.
-/
namespace Classification.General.PreInner

open Mass LinePrice DigitBand Projection

variable {b k u v w P Q D X Y G R : Nat} {z : Weight} {A c a : Int} {rate : Rate}

/-- The clock interval in the two-digit grid has first digit zero.
The spatial cut in the one-digit grid has room for a quadratic entry. -/
def Toll (b : Nat) (A : Int) (u v w : Nat) : Prop :=
  ∃ (z : Weight) (rate : Rate), z.Valid ∧ Bound b z A (StableNonzero b) rate ∧
    rate.num*(z.q^(b-1)*(before z b v-before z b u)) <
      rate.den*(geom z b*(geom z b-before z b w))

def Out (b : Nat) (A : Int) (u v w k : Nat) : Prop :=
  ∀ {lo hi τ e : Nat} {x : Nat → Nat} {p : Int},
    PortionHit b A (b^(k+2)) lo hi x τ e → StableNonzero b p → PortionPhase b A lo hi x p →
    u*b^k ≤ lo → hi ≤ v*b^k → x lo ≤ w*b^(k+1)+(k+1)*(k+1) → False

private theorem one (hb : 2 ≤ b) (hz : z.Valid) (hw : w ≤ b) :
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

private theorem spare (gap : P*X < Q*(G-D)) (pos : 0 < R)
    (tiny : (Q*G+1)*(Y-D*R) ≤ G*R) : P*(X*R) < Q*(G*R-Y) := by
  have room : Q*(Y-D*R) < R := by
    have ok := Nat.succ_mul (Q*G) (Y-D*R)
    rw [ok,Nat.mul_comm Q G,Nat.mul_assoc] at tiny
    by_cases none : Y-D*R = 0
    · rw [none,Nat.mul_zero]; exact pos
    exact Nat.lt_of_mul_lt_mul_left (a := G) (by omega)
  have enough := Nat.mul_le_mul_right R gap
  rw [Nat.succ_mul,Nat.mul_assoc,Nat.mul_assoc Q,Nat.sub_mul] at enough
  have excess := Nat.mul_le_mul_left Q (show G*R-D*R ≤ G*R-Y+(Y-D*R) by omega)
  rw [Nat.mul_add] at excess
  omega

private theorem small (hb : 2 ≤ b) (hz : z.Valid) (hw : w ≤ b) (Q : Nat) :
    ∃ N, ∀ k ≥ N, ∀ y ≤ b^(k+2), y ≤ w*b^(k+1)+(k+1)*(k+1) →
      (Q*geom z b^2+1)*(cumulative z b (k+2) y-before z b w * geom z b * geom z b^k)
      ≤ geom z b^2*geom z b^k := by
  obtain ⟨d,ctl⟩ := GridContinuity.forward hb hz (Q*geom z b^2+1)
  obtain ⟨M,big⟩ := affine_pow hb 2 (d+2)
  refine ⟨M+M+d,?_⟩
  intro k hk y hy input
  rw [Nat.mul_assoc (before z b w),← Nat.pow_succ',
    ← DigitBand.digit z (by omega) hw,← Nat.pow_add,Nat.add_comm 2 k]
  by_cases done : y ≤ w*b^(k+1)
  · have fit : w*b^(k+1) ≤ b^(k+2) := by
      rw [Nat.pow_succ' (n := k+1)]
      exact Nat.mul_le_mul_right _ hw
    have rev := cumulative_mono hz (by omega : 0 < b) done fit
    rw [Nat.sub_eq_zero_of_le rev,Nat.mul_zero]
    exact Nat.zero_le _
  let m := k+2-d
  have hl : k+1 < b^(m/2) := by have := big (m/2) (by unfold m; omega); unfold m at *; omega
  have hr : k+1 < b^(m-m/2) := by have := big (m-m/2) (by unfold m; omega); unfold m at *; omega
  have bound := Nat.mul_lt_mul_of_lt_of_lt hl hr
  rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)] at bound
  apply ctl _ (by omega) _ _ (show w*b^(k+1) ≤ y by omega) hy
  change y-w*b^(k+1) ≤ b^m
  omega

private theorem incompatible (hb : 2 ≤ b) (hz : z.Valid)
    (low : (lineRate b z A c a).LE rate)
    (test : P*(lineRate b z A c a).den ≤ Q*(lineRate b z A c a).num)
    (sharp : rate.num*Q < rate.den*P) : False := by
  have pos : 0 < (lineRate b z A c a).den :=
    ((Rate.Positive.pow (x := ⟨geom z b,z.q^(b-1)⟩)
      ⟨geom_pos hz (by omega),Nat.pow_pos hz.qpos⟩ _).mul ((weight_pos hz).pow _)).2
  have a₁ := Nat.mul_le_mul_left rate.den test
  have a₂ := Nat.mul_le_mul_left Q low
  have a₃ := Nat.mul_lt_mul_of_pos_right sharp pos
  rw [← Nat.mul_assoc,Nat.mul_left_comm rate.den Q] at a₁
  rw [Nat.mul_comm _ rate.den,← Nat.mul_assoc Q rate.num,Nat.mul_comm Q rate.num] at a₂
  omega

private structure Trial (b u v w : Nat) (A : Int) where
  k : Nat
  l : Nat
  h : Nat
  lead : Nat
  excess : Nat
  x : Nat → Nat
  hit : PortionHit b A (b^(k+2)) l h x lead excess
  phase : ∃ p, StableNonzero b p ∧ PortionPhase b A l h x p
  start : u*b^k ≤ l
  stop : h ≤ v*b^k
  height : x l ≤ w*b^(k+1)+(k+1)*(k+1)

theorem Toll.eventual (hb : 3 ≤ b) (ord : u < v) (cap : v ≤ b) (fit : w ≤ b)
    (price : Toll b A u v w) : ∃ N, ∀ k ≥ N, Out b A u v w k := by
  have base : 2 ≤ b := by omega
  have pos : 0 < b := by omega
  obtain ⟨z,rate,hz,low,strict⟩ := price
  let time := z.q^(b-1)*(before z b v-before z b u)
  let gain := geom z b*(geom z b-before z b w)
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
  have gap : P*time < Q*(geom z b^2-before z b w*geom z b) := by
    rw [Nat.pow_two, Nat.mul_comm (before z b w), ← Nat.mul_sub]
    change P*time < Q*gain
    unfold P Q
    rw [Nat.add_mul,Nat.add_mul rate.den,Nat.mul_comm gain time]
    omega
  have large := Nat.pow_le_pow_right pos (by decide : 1 ≤ 2)
  rw [Nat.pow_one] at large
  have scaled (j k : Nat) (hj : j ≤ b) :
      cumulative z b (k+2) (j*b^k) = z.q^(b-1)*before z b j*geom z b^k := by
    rw [Nat.add_comm k 2,cumulative_refine z pos (by omega : j ≤ b^2),one base hz hj]
  obtain ⟨B,hB⟩ := small base hz fit Q
  apply Classical.byContradiction
  intro fails
  have many (n : Nat) : ∃ t : Trial b u v w A, n+B ≤ t.k := by
    apply Classical.byContradiction
    intro none
    apply fails
    refine ⟨n+B,?_⟩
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
    have bot := hit.below _ (Nat.le_refl _) hit.nonempty
    have tiny := hB (r n).k (by have := deep n; omega) _ (Nat.le_of_lt bot) (r n).height
    dsimp only
    rw [Nat.add_sub_cancel,hit.record_start (r n).start,hit.record_end (r n).stop,
        cumulative_top z pos,scaled v _ cap,scaled u _ (by omega), ← Nat.sub_mul,
        ← Nat.mul_sub, Nat.add_comm (r n).k 2, Nat.pow_add (geom z b)]
    rw [Nat.add_comm (r n).k 2] at tiny
    exact spare gap (Nat.pow_pos (geom_pos hz pos)) tiny
  have rot (k : Nat) (_ : 0 ≤ k) : Matched.Rotates (b^k) (StableNonzero b) :=
    fun t _ _ h => h.advance t
  obtain ⟨c,a,line,against⟩ := bernoulli_lines (P := P) (Q := Q) (level := 2)
    hb hz hP all (fun n => (r n).hit) (fun n => (r n).phase) rot ord (by omega)
    (fun N => ⟨N,Nat.le_refl _,high N⟩)
  exact incompatible base hz (low c a line) against sharp

end Classification.General.PreInner
