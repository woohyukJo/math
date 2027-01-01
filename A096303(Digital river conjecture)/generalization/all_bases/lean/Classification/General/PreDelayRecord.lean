import Classification.General.PreDelayPrice

/-!
Each strict pair of cuts propagates an upper bound on the running
record. Counterexamples arbitrarily far out in the order would force
a realized line above the corresponding price. This argument may be
applied with a different weight at every step of the finite trace.
-/
namespace Classification.General.PreDelay
open Mass Matched LinePortion LinePrice DigitBand

variable {b k u h l t v w P Q : Nat} {x : Nat → Nat}
    {A : Int} {allow : Int → Prop} {c : Cut}

def record (b k l t : Nat) (x : Nat → Nat) (u : Nat) :=
  portionRecord (b^(3+k)) l t x (u*b^k)

def Step (b : Nat) (A : Int) (allow : Int → Prop) (u h v w : Nat) : Prop :=
  ∃ K, ∀ k ≥ K, ∀ {l t τ e : Nat} {x : Nat → Nat} {p : Int},
    PortionHit b A (b^(3+k)) l t x τ e → allow p → PortionPhase b A l t x p →
    record b k l t x u ≤ h*b^k → record b k l t x v ≤ w*b^k

private theorem incompatible {a c slope : Int} {R : Rate} {z : Weight} (hb : 2 ≤ b) (hz : z.Valid)
    (low : (lineRate b z a c slope).LE R)
    (test : P*(lineRate b z a c slope).den ≤ Q*(lineRate b z a c slope).num)
    (sharp : R.num*Q < R.den*P) : False := by
  have pos : 0 < (lineRate b z a c slope).den :=
    ((Rate.Positive.pow (x:=⟨geom z b,z.q^(b-1)⟩)
      ⟨geom_pos hz (by omega),Nat.pow_pos hz.qpos⟩ _).mul ((weight_pos hz).pow _)).2
  have a₁ := Nat.mul_le_mul_left R.den test
  have a₂ := Nat.mul_le_mul_left Q low
  have a₃ := Nat.mul_lt_mul_of_pos_right sharp pos
  rw [← Nat.mul_assoc,Nat.mul_left_comm R.den Q] at a₁
  rw [Nat.mul_comm _ R.den,← Nat.mul_assoc Q R.num,Nat.mul_comm Q R.num] at a₂
  omega

private structure Trial (b u h v w : Nat) (A : Int) (allow : Int → Prop) where
  k : Nat
  l : Nat
  t : Nat
  lead : Nat
  excess : Nat
  x : Nat → Nat
  hit : PortionHit b A (b^(3+k)) l t x lead excess
  phase : ∃ p, allow p ∧ PortionPhase b A l t x p
  small : record b k l t x u ≤ h*b^k
  high : w*b^k < record b k l t x v

theorem scaled_cut {z : Weight} {τ e : Nat}
    (hb : 2 ≤ b) (hz : z.Valid)
    (hit : PortionHit b A (b^(3+k)) l t x τ e)
    (price : P*(cumulative z b 3 v-cumulative z b 3 u) <
      Q*(cumulative z b 3 w-cumulative z b 3 h))
    (uFit : u ≤ b^3) (vFit : v ≤ b^3) (hFit : h ≤ b^3) (wFit : w ≤ b^3)
    (small : record b k l t x u ≤ h*b^k) (high : w*b^k ≤ record b k l t x v) :
    P*(cumulative z b (3+k) (v*b^k)-cumulative z b (3+k) (u*b^k)) <
    Q*(cumulative z b (3+k) (record b k l t x v)-cumulative z b (3+k) (record b k l t x u)) := by
  have pos : 0 < b := by omega
  have low := cumulative_mono hz pos small
    (by rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hFit : h*b^k ≤ b^(3+k))
  have top := cumulative_mono hz pos high (hit.record_bound _)
  have fee := Nat.mul_lt_mul_of_pos_right price (Nat.pow_pos (n:=k) (geom_pos hz pos))
  rw [Nat.mul_assoc,Nat.mul_assoc Q,Nat.sub_mul,Nat.sub_mul,
    ← cumulative_refine z pos vFit,← cumulative_refine z pos uFit,
    ← cumulative_refine z pos wFit,← cumulative_refine z pos hFit] at fee
  exact Nat.lt_of_lt_of_le fee (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.sub_le_sub_right top _) (Nat.sub_le_sub_left low _)))

theorem single (hb : 128 ≤ b) (rot : ∀ k, 8 ≤ k → Rotates (b^k) allow)
    (bound : Bound b (wt b c.strong) A allow (rate b (wt b c.strong)))
    (ok : segment b u h c = true) : Step b A allow u h c.clock c.height := by
  let z := wt b c.strong
  have hz : z.Valid := valid hb _
  have base : 2 ≤ b := by omega
  have size := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 2 ≤ 3)
  obtain ⟨ord,vFit,row,wFit,debit⟩ := of_decide_eq_true ok
  let time := cumulative z b 3 c.clock-cumulative z b 3 u
  let gain := cumulative z b 3 c.height-cumulative z b 3 h
  let R := rate b z
  let P := R.num+gain
  let Q := R.den+time
  change R.num*time < R.den*gain at debit
  have sharp : R.num*Q < R.den*P := by
    unfold Q P
    rw [Nat.mul_add,Nat.mul_add R.den,Nat.mul_comm R.den R.num]
    omega
  have pos : 0 < P := by
    by_cases zero : P=0
    · rw [zero,Nat.mul_zero] at sharp; omega
    omega
  have gap : P*time < Q*gain := by
    unfold P Q
    rw [Nat.add_mul,Nat.add_mul R.den,Nat.mul_comm time gain]
    omega
  apply Classical.byContradiction
  intro fails
  have many (n : Nat) : ∃ r : Trial b u h c.clock c.height A allow, n ≤ r.k := by
    apply Classical.byContradiction
    intro none
    apply fails
    refine ⟨n,?_⟩
    intro k hk l t τ e x p hit group phase small
    exact Nat.le_of_not_gt fun big => none ⟨⟨k,l,t,τ,e,x,hit,⟨p,group,phase⟩,small,big⟩,hk⟩
  obtain ⟨r,deep⟩ := Classical.axiomOfChoice many
  have all (j : Nat) : ∃ N, ∀ n ≥ N, j ≤ 3+(r n).k :=
    ⟨j,fun n hn => by have := deep n; omega⟩
  have high (n : Nat) :
      let V := 3+(r n).k
      let f := portionRecord (b^V) (r n).l (r n).t (r n).x
      let mass := cumulative z b V
      let s := u*b^(V-3)
      let t := c.clock*b^(V-3)
      P*(mass t-mass s) < Q*(mass (f t)-mass (f s)) := by
    dsimp only
    rw [Nat.add_sub_cancel_left]
    exact scaled_cut (u:=u) (v:=c.clock) (h:=h) (w:=c.height) base hz (r n).hit gap
      (by omega) (by omega) (by omega) (by omega) (r n).small (Nat.le_of_lt (r n).high)
  obtain ⟨d,v',line,against⟩ := bernoulli_lines (P:=P) (Q:=Q) (level:=3)
    (by omega : 3 ≤ b) hz pos all (fun n => (r n).hit)
    (fun n => (r n).phase) rot ord (by omega) (fun n => ⟨n,Nat.le_refl _,high n⟩)
  exact incompatible base hz (bound d v' line) against sharp

end Classification.General.PreDelay
