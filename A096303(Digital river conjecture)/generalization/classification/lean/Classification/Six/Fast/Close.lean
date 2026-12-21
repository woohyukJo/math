import Classification.Six.Fast.Last
import Classification.Six.Strip

namespace Classification.Six.Fast

/-- The suffixes of length 216 occupy digits four and five in
    the next place, so adding t never carries beyond that digit. -/
theorem clockDigits {h I t : Nat} (hh : 22≤h) (eq : I+432=6^(h-1)) (lt : t<432) :
    R.s (I+t)=R.s I+R.s t := by
  obtain ⟨u,b⟩ : 1296 ∣ 6^(h-1) := Nat.pow_dvd_pow 6 (by omega : 4≤h-1)
  let A := u-1
  let q := t/216
  let r := t%216
  have row : q<2 := by unfold q;omega
  have low : r<216 := by unfold r;omega
  have tail : q*216+r=t := by unfold q r;omega
  have origin : (6*A+4)*216=I := by unfold A;omega
  have next : (6*A+(4+q))*216+r=I+t := by omega
  have a : R.s ((6*A+4)*216+0)=R.s (6*A+4)+R.s 0 := R.prefixSum _ 3 _ (by decide)
  have d : R.s (q*216+r)=R.s q+R.s r := R.prefixSum _ 3 _ low
  have f : R.s ((6*A+(4+q))*216+r)=R.s (6*A+(4+q))+R.s r := R.prefixSum _ 3 _ low
  have l : R.s (6*A+4)=R.s A+4 := R.digit _ _ (by decide)
  have m : R.s (6*A+(4+q))=R.s A+(4+q) := R.digit _ _ (by change _<6;omega)
  rw [origin,Nat.add_zero,R.s_zero] at a
  rw [tail,R.small q (by change q<6;omega)] at d
  rw [next] at f
  omega

/-- Removing the units digit reduces the position identity to the
    same two clock blocks. -/
theorem positionDigits {h I t : Nat} (hh : 22≤h) (eq : I+432=6^(h-1)) (lt : t<2592) :
    R.s (6*I+t)=R.s (6*I)+R.s t := by
  have d : R.s t=R.s (t/6)+t%6 := R.s_div t
  have z : R.s (6*I+0)=R.s I+0 := R.digit _ _ (by decide)
  have p : R.s (6*(I+t/6)+t%6)=R.s (I+t/6)+t%6 := R.digit _ _ (by change _<6;omega)
  rw [Nat.add_zero,Nat.add_zero] at z
  rw [show 6*(I+t/6)+t%6=6*I+t by omega,clockDigits hh eq (by omega)] at p
  omega

private theorem liftLast {h I i x j y : Nat} (hh : 22≤h) (eq : I+432=6^(h-1))
    (endTime : j≤432) (localPath : Below 4 2592 i x j y) :
    i≤j ∧ Below 4 (6^h) (I+i) (6*I+x) (I+j) (6*I+y) := by
  have edge : 6^h=6*I+2592 := by
    rw [show h=(h-1)+1 by omega,Nat.pow_succ',← eq]
    omega
  have shift : R.s (6*I+0)=R.s I+0 := R.digit _ _ (by decide)
  rw [Nat.add_zero,Nat.add_zero] at shift
  induction localPath with
  | refl => exact ⟨Nat.le_refl _,.refl _ _⟩
  | @step i x z j y low step rest ih =>
    obtain ⟨time,p⟩ := ih endTime
    refine ⟨by omega,.step (by omega) ?_ p⟩
    rw [clockDigits hh eq (by omega),positionDigits hh eq low,shift]
    omega

theorem close {h I x : Nat} (hh : 22≤h) (eq : I+432=6^(h-1)) (small : x≤60)
    (tag : Tagged 2 4 0 (I+2) (6*I+x)) :
    (x%5=2 ∧ Below 4 (6^h) (I+2) (6*I+x) (I+419) (6^h)) ∨
    (x%5=1 ∧ Below 4 (6^h) (I+2) (6*I+x) (I+427) (6^h+6)) := by
  have even : 2 ∣ 6^(h-1) := Nat.dvd_trans (by decide : 2 ∣ 6^1)
    (Nat.pow_dvd_pow _ (by omega))
  have ph : Tagged 2 4 0 2 x := by
    unfold Tagged phase side at tag ⊢
    rw [if_pos (by omega : (I+2)%2=0)] at tag
    rw [if_pos (by decide : 2%2=0)]
    omega
  have edge : 6^h=6*I+2592 := by
    rw [show h=(h-1)+1 by omega,Nat.pow_succ',← eq]
    omega
  rcases last small ph with ⟨r,p⟩|⟨r,p⟩
  · have g := (liftLast hh eq (by decide) p).2
    rw [← edge] at g
    exact .inl ⟨r,g⟩
  have g := (liftLast hh eq (by decide) p).2
  rw [show 6*I+2598=6^h+6 by omega] at g
  exact .inr ⟨r,g⟩

end Classification.Six.Fast
