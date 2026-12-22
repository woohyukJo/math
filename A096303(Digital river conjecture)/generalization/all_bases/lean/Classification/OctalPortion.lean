import Classification.OctalRunOrder

namespace Classification.Octal.GateBound
open Clock

variable {h a d u i j r M : Nat} {w : Int}

/-- Extend an ordinary exact path by the positive branch of the
    signed comparison. The new value may be the high output itself. -/
private theorem appendTrial {k x : Nat} (path : Ascend.Path (a+d) k x j w.toNat)
    (pos : 0≤w) (out : 0≤trial O h (a+d) j w) :
    Ascend.Path (a+d) k x (j+1) (trial O h (a+d) j w).toNat := by
  apply path.trans
  refine .step ?_ (.refl _ _)
  rw [trial,if_pos pos] at out ⊢
  omega

/-- Follow the last nonnegative portion backwards. At row i itself
    use only an advancing input after a repeat, unless the original
    input was already covered by the bound M. -/
private theorem portionTo (s : Scene h a d u) (wide : 7*h+5≤M)
    (source : (i=0 ∧ 8^h≤u+M) ∨ RepeatAt h (a+d) u i)
    (p : Run O h (a+d) u j r w) (hi : j<8^h) (pos : 0≤w)
    (le : i≤j) (edge : i<j ∨ (i=0 ∧ 8^h≤u+M) ∨ trial O h (a+d) j w<((8^h:Nat):Int)) :
    ∃ k x, i≤k ∧ x≤M ∧ Envelope.Tagged a (a+d) 0 k x ∧
      Ascend.Path (a+d) k x j w.toNat := by
  have coeff : a+d≤5 := by have := s.cycle;have := s.stage;omega
  induction p with
  | init =>
    let z : Int := (8^h:Nat)-1-(u:Int)
    have start : Run O h (a+d) u 0 0 z := .init
    change 0≤z at pos
    refine ⟨0,z.toNat,le,?_,runTag s start pos,.refl _ _⟩
    by_cases near : 8^h≤u+M
    · unfold z;omega
    have rep : RepeatAt h (a+d) u 0 := by
      rw [show 0=i by omega]
      exact source.resolve_left (by omega)
    have small : trial O h (a+d) 0 z<((8^h:Nat):Int) := edge.resolve_left (by omega)
      |>.resolve_left (by omega)
    have := (RunOrder.afterRepeat s.setup hi rep start small).2
    omega
  | @advance t n v past ok small ih =>
    have next : Run O h (a+d) u (t+1) n (trial O h (a+d) t v) := .advance past ok small
    by_cases eq : i=t+1
    · subst i
      have rep := source.resolve_left (by omega)
      have ready := (edge.resolve_left (by omega)).resolve_left (by omega)
      have := (RunOrder.afterRepeat s.setup hi rep next ready).2
      exact ⟨t+1,(trial O h (a+d) t v).toNat,le,by omega,runTag s next pos,.refl _ _⟩
    by_cases nonneg : 0≤v
    · obtain ⟨k,x,lo,sz,tag,path⟩ := ih (by omega) nonneg (by omega) (.inr (.inr small))
      exact ⟨k,x,lo,sz,tag,appendTrial path nonneg pos⟩
    refine ⟨t+1,_,le,?_,runTag s next pos,.refl _ _⟩
    rw [trial,if_neg nonneg,show O.D=7 from rfl];omega
  | @repeatRow t n v past ok big ih =>
    have next : Run O h (a+d) u t (n+1) (trial O h (a+d) t v-(8^h:Nat)) :=
      .repeatRow past ok big
    refine ⟨t,_,le,?_,runTag s next pos,.refl _ _⟩
    have b := (repeatSmall O (fits O s.setup) ok big).2.2.1
    change trial O h (a+d) t v-((8^h:Nat):Int)<((7*h+(a+d):Nat):Int) at b
    omega

theorem portion (s : Scene h a d u) (rep : RepeatAt h (a+d) u i)
    (lt : i<j) (hi : j<8^h) (p : Run O h (a+d) u j r w)
    (hit : (8^h:Nat)≤trial O h (a+d) j w) :
    ∃ k x y, i≤k ∧ x≤7*h+5 ∧ 8^h≤y ∧ Envelope.Tagged a (a+d) 0 k x ∧
      Ascend.Path (a+d) k x (j+1) y := by
  have ok := (safe O s.setup.large (fits O s.setup) s.setup.init p hi).1
  have pos := (repeatSmall O (fits O s.setup) ok hit).1
  obtain ⟨k,x,lo,sz,tag,path⟩ := portionTo s (Nat.le_refl _) (.inr rep) p hi pos
    (Nat.le_of_lt lt) (.inl lt)
  exact ⟨k,x,_,lo,sz,by omega,tag,appendTrial (h:=h) path pos (by omega)⟩

theorem initialPortion (s : Scene h a d u) (near : 8^h≤u+M)
    (wide : 7*h+5≤M) (hi : j<8^h) (p : Run O h (a+d) u j r w)
    (hit : (8^h:Nat)≤trial O h (a+d) j w) :
    ∃ k x y, x≤M ∧ 8^h≤y ∧ Envelope.Tagged a (a+d) 0 k x ∧
      Ascend.Path (a+d) k x (j+1) y := by
  have ok := (safe O s.setup.large (fits O s.setup) s.setup.init p hi).1
  have pos := (repeatSmall O (fits O s.setup) ok hit).1
  obtain ⟨k,x,_,sz,tag,path⟩ := portionTo (i:=0) s wide (.inl ⟨rfl,near⟩) p hi pos
    (Nat.zero_le _) (.inr (.inl ⟨rfl,near⟩))
  exact ⟨k,x,_,sz,by omega,tag,appendTrial (h:=h) path pos (by omega)⟩

end Classification.Octal.GateBound
