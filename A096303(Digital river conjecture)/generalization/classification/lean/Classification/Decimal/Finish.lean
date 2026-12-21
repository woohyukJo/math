import Classification.Decimal.Check
import Classification.Decimal.Digits

namespace Classification.Decimal.Scale

variable (s : Scale) {k m i z : Nat}

theorem afterSpec (g : after k i z=true) :
    s.val i z<10^s.h ∧ D.Reaches s.d (s.val i z) s.target ∧ s.target<10^(s.h+s.h) := by
  induction k generalizing i z with
  | zero =>
    simp only [after,valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at g
    obtain ⟨⟨⟨a,b⟩,rfl⟩,rfl⟩ := g
    have v := s.valSmall a b
    exact ⟨v,D.reachRefl _ _,Nat.lt_of_lt_of_le v (D.pow_mono (by omega : s.h≤s.h+s.h))⟩
  | succ k ih =>
    simp only [after,valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨⟨a,b⟩,low⟩,next⟩ := g
    have t := ih next
    refine ⟨s.valSmall a b,D.reachTrans ?_ t.2.1,t.2.2⟩
    refine ⟨1,?_⟩
    change s.val i z+D.s (s.val i z)+s.d=_
    have := s.valDigits a b
    have := s.change
    unfold val at *
    rw [Nat.add_mul]
    omega

theorem beforeSpec (lim : m<100000) (g : before k m i z=true) :
    Terminal.Tail D s.h 2 s.d s.target m (s.val i z) := by
  induction m generalizing i z with
  | zero => rw [Terminal.Tail];exact s.afterSpec g
  | succ m ih =>
    simp only [before,valid,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨⟨a,b⟩,low⟩,next⟩ := g
    rw [Terminal.Tail]
    refine ⟨s.valSmall a b,_,?_,ih (by omega) next⟩
    have := s.valDigits a b
    rw [digEq m (by omega)]
    unfold val at *
    rw [Nat.succ_mul]
    omega

end Classification.Decimal.Scale
