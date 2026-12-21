import Classification.Decimal.PairCycle.LagBound

namespace Classification.Decimal.PairCycle
open Ascend (Path)
open Envelope (Track phase)

variable {n i j k x y z : Nat}

/-- An uninterrupted portion of the excess above seven tenths,
    bounded above by the remaining three tenths. -/
inductive Strip (n : Nat) : Nat → Nat → Nat → Nat → Prop
  | start {i x} (small : x<3*10^n) : Strip n i x i x
  | step {i x j y z} (past : Strip n i x j y) (eq : z+D.s j=y+D.s y)
      (small : z<3*10^n) : Strip n i x (j+1) z

theorem Strip.path (g : Strip n i x j y) : Path 0 i x j y := by
  induction g with
  | start => exact .refl _ _
  | step _ eq _ ih => exact ih.trans (.step (by rw [Nat.add_zero];exact eq) (.refl _ _))

theorem Strip.top (g : Strip n i x j y) : y<3*10^n := by
  cases g <;> assumption

theorem Strip.cut (g : Strip n i x j y) (lo : i≤k) (hi : k≤j) :
    ∃ z, Strip n i x k z ∧ Strip n k z j y := by
  induction g with
  | start h =>
    rw [show k=i by omega]
    exact ⟨x,.start h,.start h⟩
  | @step t v u past eq h ih =>
    by_cases e : k=t+1
    · subst k;exact ⟨u,.step past eq h,.start h⟩
    obtain ⟨z,b,r⟩ := ih (by omega)
    exact ⟨z,b,.step r eq h⟩

theorem Strip.unique (g : Strip n i x j y) (p : Path 0 i x j z) : y=z := by
  induction p generalizing y with
  | refl =>
    cases g with
    | start => rfl
    | step past _ _ => have := past.path.order;omega
  | @step t v w l u eq r ih =>
    have := r.order
    obtain ⟨a,b,d⟩ := g.cut (Nat.le_succ t) (by omega : t+1≤l)
    have same : a=w := by
      cases b with
      | step past e _ =>
        have h := Envelope.fromPath past.path
        rw [h.same rfl] at e;omega
    subst a
    exact ih d

theorem Strip.noHit (g : Strip n i x j y) (tag : Tag 0 6 i x) (big : 2≤n)
    (finish : 3*10^n≤j) (time : i≤3*10^n) (good : i%10≤2) : x≤i := by
  by_cases low : x≤i
  · exact low
  have align : 100 ∣ 3*10^n := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 10 big) _
  obtain ⟨t,v,lim,hit,p⟩ := exit (by unfold Mode;decide : Mode 0 6) tag align time
    (by unfold Ready;omega)
  obtain ⟨z,b,_⟩ := g.cut p.order (by omega)
  have := b.unique p
  have := b.top
  omega

theorem Strip.append (g : Strip n i x j y) (r : Strip n j y k z) : Strip n i x k z := by
  induction r with
  | start => exact g
  | step _ eq sm ih => exact .step ih eq sm

theorem Strip.lag (g : Strip n i x j y) (tag : Tag 0 6 i x) (big : 2≤n)
    (time : j<10^n) (tail : Strip n j y k z) (finish : 3*10^n≤k) :
    Lag (i+1) x (j+1) y := by
  induction g with
  | start =>
    apply Lag.start
    unfold Tag at tag
    unfold Stamp phase
    split at tag <;> split <;> omega
  | @step t v w past eq sm ih =>
    have full : Strip n t v k z := by
      have b : Strip n t v (t+1) w := .step (.start past.top) eq sm
      exact b.append tail
    have test := full.noHit (tag.path (by unfold Mode;decide) past.path) big finish (by omega)
    apply Lag.step (ih (by omega) full) (by intro a;have := test (by omega);omega)
    · have := D.nextDigit t;omega
    have := residue t
    have := residue v
    unfold phase;omega

theorem oneStep (p : Path 0 i x (i+1) y) : y+D.s i=x+D.s x := by
  cases p with
  | step e path =>
    rw [(Envelope.fromPath path).same rfl]
    exact e

/-- At clock zero the checkpoint test excludes survival. A later small
    entry that survives to the end stays far from the top at that time. -/
theorem Strip.squeeze (big : 22≤n) (g : Strip n i x (10^(n+1)) y)
    (tag : Tag 0 6 i x) (init : i=0 ∨ x≤9*n+40) :
    y≤10^n+10^(n-1) := by
  have grow : 300*n+600<10^n := Reverse.growth D _ (by omega)
  have finish : 3*10^n≤10^(n+1) := by rw [Nat.pow_succ'];omega
  have small : x≤9*n+40 := by
    rcases init with e|e
    · subst i;have := g.noHit tag (by omega) finish (by omega) (by decide)
      omega
    exact e
  have close : ∃ t v, 10^n≤t ∧ 40*v≤37*10^n ∧ Stamp 6 0 0 t v ∧
      Track 0 0 t v (10^(n+1)) y := by
    by_cases late : 10^n≤i
    · exact ⟨i,x,late,by omega,ofTag (.inr rfl) tag,Envelope.fromPath g.path⟩
    obtain ⟨z,b,r⟩ := g.cut (by omega : i≤10^n-1) (by omega)
    have trail := b.lag tag (by omega) (by omega) r finish
    rw [Nat.sub_add_cancel (by omega : 1≤10^n)] at trail
    have gap := quarter (by omega) small trail
    obtain ⟨v,l,a⟩ := r.cut (by omega : 10^n-1≤10^n) (by omega)
    have eq : v+D.s (10^n-1)=z+D.s z := by
      have p : Path 0 (10^n-1) z ((10^n-1)+1) v := by
        rw [Nat.sub_add_cancel (by omega : 1≤10^n)];exact l.path
      exact oneStep p
    have : D.s z≤9*n := D.lowDigits _ _ (by change _<10^n;omega)
    have ph := tag.path (by unfold Mode;decide) (b.path.trans l.path)
    exact ⟨10^n,v,Nat.le_refl _,by omega,ofTag (.inr rfl) ph,Envelope.fromPath a.path⟩
  obtain ⟨t,v,lo,gap,ph,p⟩ := close
  exact afterGap big lo (Nat.le_refl _) gap (by decide) ph p

end Classification.Decimal.PairCycle
