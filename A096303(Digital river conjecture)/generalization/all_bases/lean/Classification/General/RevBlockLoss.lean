import Classification.General.BlockLoss

/-!
In the first leading-digit cell no new spatial discount is possible.
Charge every other cell's new discount to its immediate predecessor,
which is a complete cell and has a larger digit weight. The recurrence
for the resulting prefix bound is the same as for a complete power.
-/
namespace Classification.General.RevBlock

open Mass Block

variable {b n a x G T m v : Nat} {z : Weight}

def budget (G T : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => G*(budget G T n + (n-1)/2*T^n)

private def fee (z : Weight) (b n a : Nat) :=
  (if a = 0 then 0 else digit z b a) * ((n-1)/2*(z.q^(b-1))^n)

private theorem lost_zero_lead (hb : 2 ≤ b) (hx : x < b^n) :
    lost z b (n+1) x = digit z b 0 * lost z b n x := by
  have eq (t : Nat) (ht : t ≤ (b-1)*n) :
      scaled z ((b-1)*(n+1)) t = digit z b 0 * scaled z ((b-1)*n) t := by
    rw [Nat.mul_succ,scaled,show (b-1)*n+(b-1)-t = ((b-1)*n-t)+(b-1) by omega,
      Nat.pow_add,digit,scaled,scaled,Nat.sub_zero,Nat.pow_zero,Nat.one_mul]
    ac_rfl
  unfold lost spatial levelMass
  rw [eq _ (digits_power_bound hb hx),eq _ (score_bound hb hx), Nat.mul_sub]

private theorem part (hb : 2 ≤ b) (hz : z.Valid) (ha : a < b) (hx : x ≤ b^n) :
    sumLevels (fun i => lost z b (n+1) (a*b^n+i)) x ≤
      digit z b a * sumLevels (lost z b n) x + fee z b n a := by
  by_cases zero : a = 0
  · subst a
    rw [fee,if_pos rfl,Nat.zero_mul,Nat.zero_mul,Nat.add_zero,← sumLevels_mul]
    apply sumLevels_le
    intro i hi
    rw [Nat.zero_add,lost_zero_lead hb (Nat.lt_of_lt_of_le hi hx)]
    exact Nat.le_refl _
  let extra (i : Nat) := if i < (n-1)/2 then (z.q^(b-1))^n else 0
  calc
    _ ≤ sumLevels (fun i => digit z b a * (lost z b n i + extra i)) x :=
        sumLevels_le (fun _ hi => lost_prefix hb hz ha (Nat.lt_of_lt_of_le hi hx))
    _ ≤ _ := by
      rw [sumLevels_mul,sumLevels_plus,Nat.mul_add,fee,if_neg zero]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (sum_initial_le _ _ _)) _

private theorem payment (hz : z.Valid) (ha : a < b) (n : Nat) :
    before z b (a-1)*((n-1)/2*(z.q^(b-1))^n) + fee z b n a ≤
    before z b a*((n-1)/2*(z.q^(b-1))^n) := by
  rw [fee,← Nat.add_mul]
  apply Nat.mul_le_mul_right
  cases a with
  | zero => simp
  | succ i =>
    rw [Nat.add_sub_cancel,if_neg (Nat.succ_ne_zero _),before_succ hz (by omega : i < b)]
    exact Nat.add_le_add_left (scaled_antitone hz (Nat.le_succ _) (by omega)) _

private theorem complete (hb : 2 ≤ b) (hz : z.Valid) (ha : a ≤ b) (n : Nat) :
    sumLevels (lost z b (n+1)) (a*b^n) ≤
      before z b a * loss z b n + before z b (a-1)*((n-1)/2*(z.q^(b-1))^n) := by
  induction a with
  | zero => simp [before_zero,sumLevels]
  | succ a ih =>
    rw [Nat.succ_mul, sumLevels_split, before_succ hz ha,Nat.add_sub_cancel,Nat.add_mul]
    have first := ih (by omega)
    have last := part (n:=n) hb hz ha (Nat.le_refl _)
    have charge := payment hz ha n
    unfold loss
    unfold loss at first
    omega

private theorem local_step (hb : 2 ≤ b) (hz : z.Valid)
    (ha : a < b) (hx : x ≤ b^n)
    (ih : ∀ j ≤ b^n, (geom z b)^n * sumLevels (lost z b n) j ≤
      budget (geom z b) (z.q^(b-1)) n * sumLevels (levelMass z b n) j) :
    (geom z b)^n * sumLevels (lost z b (n+1)) (a*b^n+x) ≤
    (budget (geom z b) (z.q^(b-1)) n + (n-1)/2*(z.q^(b-1))^n) *
      sumLevels (levelMass z b (n+1)) (a*b^n+x) := by
  let G := geom z b
  let T := z.q^(b-1)
  let B := budget G T n
  let H := (n-1)/2*T^n
  let F := before z b a
  let L := digit z b a
  let X := sumLevels (lost z b n) x
  let Y := sumLevels (levelMass z b n) x
  have whole : loss z b n ≤ B := by
    have h := ih _ (Nat.le_refl _)
    rw [levelMass_total hb hz,Nat.mul_comm (budget _ _ _)] at h
    exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (geom_pos hz (by omega)))
  have raw : sumLevels (lost z b (n+1)) (a*b^n+x) ≤ F*B+L*X+F*H := by
    rw [sumLevels_split]
    have small := complete hb hz (Nat.le_of_lt ha) n
    have tail := part hb hz ha hx
    have charge := payment hz ha n
    have add := Nat.mul_le_mul_left (before z b a) whole
    unfold X L F H T
    omega
  have mass : sumLevels (levelMass z b (n+1)) (a*b^n+x) = F*G^n+L*Y := by
    rw [sumLevels_split,levelMass_blocks hb hz (Nat.le_of_lt ha),levelMass_total hb hz]
    unfold F G L Y
    rw [← sumLevels_mul]
    exact congrArg (_+·) (sumLevels_congr (fun _ u =>
      levelMass_digit hb z ha (Nat.lt_of_lt_of_le u hx)))
  rw [mass]
  have slice : G^n*X ≤ B*Y := ih x hx
  calc
    _ ≤ G^n*(F*B+L*X+F*H) := Nat.mul_le_mul_left _ raw
    _ = (B+H)*(F*G^n)+L*(G^n*X) := by simp only [Nat.add_mul,Nat.mul_add]; ac_rfl
    _ ≤ (B+H)*(F*G^n)+L*((B+H)*Y) := by
      apply Nat.add_le_add_left
      exact Nat.mul_le_mul_left _ (Nat.le_trans slice (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    _ = (B+H)*(F*G^n+L*Y) := by rw [Nat.mul_add]; ac_rfl

theorem all_prefixes (hb : 2 ≤ b) (hz : z.Valid) (n : Nat) :
    ∀ j ≤ b^n, (geom z b)^n * sumLevels (lost z b n) j ≤
      budget (geom z b) (z.q^(b-1)) n * sumLevels (levelMass z b n) j := by
  induction n with
  | zero =>
    intro j le
    have none : sumLevels (lost z b 0) j ≤ 0 :=
      Nat.le_trans (sumLevels_mono _ le) (Nat.le_of_eq (loss_zero _ _))
    rw [show sumLevels (lost z b 0) j = 0 by omega, Nat.mul_zero]
    exact Nat.zero_le _
  | succ n ih =>
    intro j le
    have pos : 0 < b^n := Nat.pow_pos (by omega)
    obtain ⟨a,x,ha,hx,eq⟩ : ∃ a x, a < b ∧ x ≤ b^n ∧ j=a*b^n+x := by
      by_cases top : j = b^(n+1)
      · refine ⟨b-1,b^n,by omega,Nat.le_refl _,?_⟩
        rw [← Nat.succ_mul,show (b-1).succ=b by omega,← Nat.pow_succ',top]
      exact ⟨j/b^n,j%b^n,(Nat.div_lt_iff_lt_mul pos).mpr
        (by rw [← Nat.pow_succ']; exact Nat.lt_of_le_of_ne le top),
        Nat.le_of_lt (Nat.mod_lt _ pos),by rw [Nat.mul_comm,Nat.div_add_mod]⟩
    rw [eq,budget,Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc (geom _ _)]
    exact Nat.mul_le_mul_left _ (local_step hb hz ha hx ih)

end Classification.General.RevBlock
