import Classification.OctalScale

namespace Classification.Octal.Scale
variable {p : Data} (s : Scale p) {x z t w k m u : Nat}

theorem afterSpec (g : after p k x z=true) :
    s.val x z<8^s.h ∧ O.Reaches s.d (s.val x z) s.target ∧ s.target<8^(s.h+s.h) := by
  induction k generalizing x z with
  | zero =>
    simp only [after,Bool.and_eq_true,beq_iff_eq] at g
    obtain ⟨⟨small,rfl⟩,rfl⟩ := g
    have v := s.small small
    exact ⟨v,O.reachRefl _ _,Nat.lt_of_lt_of_le v
      (Nat.pow_le_pow_right (by decide : 0<8) (by omega))⟩
  | succ k ih =>
    simp only [after,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨ok,low⟩,next⟩ := g
    have r := ih next
    refine ⟨s.small ok,O.reachTrans ?_ r.2.1,r.2.2⟩
    refine ⟨1,?_⟩
    change s.val x z+O.s (s.val x z)+s.d=_
    have := s.digits ok
    have := s.change
    unfold val at *
    rw [Nat.add_mul,Nat.add_mul]
    omega

theorem beforeSpec (lim : m<32768) (g : before p k m x z=true) :
    Terminal.Tail O s.h p.a s.d s.target m (s.val x z) := by
  induction m generalizing x z with
  | zero => rw [Terminal.Tail];exact s.afterSpec g
  | succ m ih =>
    simp only [before,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨ok,low⟩,next⟩ := g
    rw [Terminal.Tail]
    refine ⟨s.small ok,_,?_,ih (by omega) next⟩
    have := s.digits ok
    rw [digEq m (by omega)]
    unfold val at *
    rw [Nat.add_mul]
    omega

theorem terminal (g : test p t w z k=true)
    (hit : O.Reaches (Clock.drift O s.h p.a) u (Terminal.mark O s.h t w)) :
    Gate.Chain O s.h p.a s.d 1 u s.target := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at g
  obtain ⟨⟨⟨⟨ht,early⟩,small⟩,eq⟩,next⟩ := g
  have room := s.room
  apply Terminal.fromMark O s.fits (by change t<8^s.h;omega) ht
    (by change w<8^s.h;omega) _ hit (s.beforeSpec (by omega) next)
  rw [digEq w small,digEq t early]
  change _=7*s.h
  have := s.start
  unfold val;omega

end Classification.Octal.Scale
namespace Classification.Octal

def Hit {p : Data} (s : Scale p) (u t w : Nat) :=
  O.Reaches (Clock.drift O s.h p.a) u (Terminal.mark O s.h t w)

theorem mergeFirst (s : Scale first) (u : Nat)
    (hit : Hit s u 39 5 ∨ Hit s u 44 7 ∨ Hit s u 47 3) :
    Gate.Chain O s.h 1 s.d 1 u s.target := by
  rcases hit with a|a|a
  · exact s.terminal checks1.1 a
  · exact s.terminal checks1.2.1 a
  exact s.terminal checks1.2.2 a

theorem mergeSecond (s : Scale second) (u : Nat)
    (hit : Hit s u 378 5 ∨ Hit s u 405 12 ∨ Hit s u 416 2) :
    Gate.Chain O s.h 2 s.d 1 u s.target := by
  rcases hit with a|a|a
  · exact s.terminal checks2.1 a
  · exact s.terminal checks2.2.1 a
  exact s.terminal checks2.2.2 a

end Classification.Octal
