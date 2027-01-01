import Classification.General.PreResetInnerScale

/-! Complementing the clock controls every input in the last h
steps before the first block. A positive old state falls by at
least h until it is small. A negative input can launch only a
state of size at most 2Dl on this interval. -/
namespace Classification.General.PreResetInner

variable {b l h L M d j t g : Nat} {allow : Int → Prop} {z : Nat → Int}

theorem Ready.price (r : Ready b l h L M) (hg : g ≤ (b+1)/2+3) (d : Nat) :
    coeff b g d ≤ 0 := by
  have := r.base
  unfold coeff
  omega

theorem Ready.local_value (r : Ready b l h L M) (hd : d+4 ≤ 3*b/5)
    (path : Trace b h g d M allow z) (hj : j ≤ 3) (ht : t ≤ b^l) :
    (word b l h d j z t : Int) = ↑(PreShort.pivot b l)+z (clock b l h d j+t) ∧
    L ≤ 2*word b l h d j z t := by
  obtain ⟨left,right⟩ := r.inside hd hj ht
  have := path.lower _ left right
  have := r.scale.2
  have := r.lower
  unfold word
  omega

theorem Ready.change (r : Ready b l h L M) (hd : d+4 ≤ 3*b/5)
    (hg : g ≤ (b+1)/2+3) (path : Trace b h g d M allow z)
    (left : clock b l h d 0-h ≤ t) (right : t < clock b l h d 0) :
    z (t+1) ≤ ↑(PreShort.bill b l) ∨ z (t+1)+↑h ≤ z t := by
  have hb := r.base
  have hb' : 2 ≤ b := by omega
  have inside := r.inside hd (Nat.zero_le 3) (Nat.zero_le _)
  rw [Nat.add_zero] at inside
  have wide := r.huge
  obtain ⟨old,near⟩ := r.preceding hd
  have lower : b^(h-1)-h*h ≤ t := by omega
  have early : t < b^(h-1) := by omega
  have charge := digits_complement hb' (h-1) (b^(h-1)-1-t) (by omega)
  rw [show b^(h-1)-1-(b^(h-1)-1-t) = t by omega,Nat.mul_sub,Nat.mul_one] at charge
  have bound := digits_power_bound hb' (by omega : b^(h-1)-1-t < b^(l+4))
  rw [Nat.mul_add] at bound
  have growth := Nat.mul_le_mul_left (b-1) wide
  rw [Nat.mul_left_comm,Nat.mul_add (b-1),Nat.mul_add (b-1)] at growth
  have level := Nat.mul_le_mul_right h (by omega : 8 ≤ b-1)
  have fee := r.price hg d
  have eq := path.move t lower early
  by_cases pos : 0 ≤ z t
  · have := path.upper t lower early
    have := r.upper
    have cost := digits_power_bound hb' (by omega : (z t).toNat < b^(l+2*M))
    rw [Nat.mul_add] at cost
    rw [step,if_pos pos,Chart.positive] at eq
    exact .inr (by omega)
  have large := Nat.mul_le_mul_left (b-1) r.long
  rw [step,if_neg pos] at eq
  exact .inl (by unfold PreShort.bill; omega)

theorem Ready.initial (r : Ready b l h L M) (hd : d+4 ≤ 3*b/5)
    (hg : g ≤ (b+1)/2+3) (path : Trace b h g d M allow z) :
    word b l h d 0 z 0 ≤ PreShort.pivot b l + PreShort.bill b l := by
  let T := clock b l h d 0-h
  have depth := r.huge
  have late := (r.preceding hd).1
  have early := (r.inside hd (Nat.zero_le 3) (Nat.zero_le _)).2
  rw [Nat.add_zero] at early
  have eq : T+h = clock b l h d 0 := Nat.sub_add_cancel (by omega)
  have init := path.upper T (by omega) (by omega)
  have limit (j : Nat) (hj : j ≤ h) :
      z (T+j) ≤ ↑(PreShort.bill b l) ∨ z (T+j)+↑(j*h : Nat) ≤ ↑(M*h : Nat) := by
    induction j with
    | zero => exact .inr (by simpa using init)
    | succ j ih =>
      have prev := ih (by omega)
      have move := r.change hd hg path (t := T+j) (Nat.le_add_right _ _) (by omega)
      rw [show T+j.succ=T+j+1 by omega,Nat.succ_mul]
      omega
  have result := limit h (Nat.le_refl _)
  rw [eq] at result
  have := Nat.mul_le_mul_right h (by omega : M ≤ h)
  unfold word
  rw [Nat.add_zero]
  omega

end Classification.General.PreResetInner
