import Quaternary.Stride.Limits
namespace Quaternary.Stride

theorem localEnd {h B : Nat} {ok : Nat → Int → Prop} (hh : 250≤h) (hb : B=L h)
    (lim : Limits h B ok) (c : Int)
    (eq : ∀ y, Within (K h) y → Chi (U (K h)) y → run (K h) 1 0 (U (K h)) y=c)
    (n q x : Nat) (y : Int) (hq : q+n=B)
    (p : Pos B q x y) (l : ok q y) (chi : Chi n y) :
    let z := run (K h) 1 0 n y
    Pos B B (iter (T (D h)) n x) z ∧ z<B ∧ (U (K h)≤n → z=c) := by
  have g := gridSize hh
  induction n generalizing q x y with
  | zero =>
    have a := lim.small q (by omega) y l
    have : 0<U (K h) := Nat.pow_pos (by decide)
    simp only [run,iter]
    rw [Nat.add_zero] at hq
    unfold Within at a
    exact ⟨hq ▸ p,by omega,by omega⟩
  | succ n ih =>
    have a := lim.small q (by omega) y l
    have m := lim.step q (by omega) y l (by rwa [show B-q=n+1 by omega])
    have r := move hh hb (by omega) p (by unfold Within at a;omega) (by unfold Within at a;omega)
    rw [show B-1-q=n by omega] at m r
    have z := ih (q+1) (T (D h) x) _ (by omega) r m
      (chiStep (by unfold K;omega) chi)
    refine ⟨?_,?_,?_⟩
    · rw [run,Nat.zero_add,iter];exact z.1
    · rw [run,Nat.zero_add];exact z.2.1
    intro u
    by_cases b : U (K h)=n+1
    · rw [← b]
      exact eq _ a (by rwa [b])
    rw [run,Nat.zero_add]
    exact z.2.2 (by omega)

/-- The nonzero classes take B+1 and B steps respectively. -/
theorem localSync (r : Nat) {h B : Nat} (hh : h=4^(scale r)) (hb : B=L h) :
    ∃ C<2*B*B, ∀ x, 2*x≤7*h → x%3≠0 →
      iter (T (D h)) (B+(if x%3=1 then 1 else 0)) x=C := by
  have ha := scaleLower r
  have := grows (scale r)
  have m : 250≤h := by omega
  have g := gridSize m
  obtain ⟨ok,lim⟩ := limits r hh hb
  have s : Collapse (K h) 1 := by unfold K;rw [hh];exact (signed r).2
  obtain ⟨c,eq⟩ := s
  have aux (x : Nat) (hx : 2*x≤7*h) (res : x%3≠0) :
      Pos B B (iter (T (D h)) (B+(if x%3=1 then 1 else 0)) x) c ∧ c<B := by
    split
    next e =>
      obtain ⟨i,hi,w,hw,hl,ph,p⟩ := firstNegative (by omega) hh hb hx e
      obtain ⟨q,y,hq,lo,u,t,a⟩ := repeatRow m hb hi hw hl ph p
      have z := localEnd m hb lim c eq (B-q) q _ y (by omega) a
        (lim.start q (by omega) y (by
          intro he
          rw [he] at a
          unfold Pos at a
          rw [Nat.zero_mul] at a
          omega) lo (by omega)) t
      dsimp only at z
      rw [z.2.2 (by omega),← iter_add,show q+1+(B-q)=B+1 by omega] at z
      exact ⟨z.1,z.2.1⟩
    next e =>
      have chi : Chi B x := by
        have := evenL (by omega : 1≤h)
        unfold Chi
        omega
      have z := localEnd m hb lim c eq B 0 x x (by omega) (by simp [Pos])
        (lim.start _ (by omega) _ (by omega) (by omega) (by omega)) chi
      dsimp only at z
      rw [z.2.2 (by omega)] at z
      exact ⟨z.1,z.2.1⟩
  let C := iter (T (D h)) (B+(if 1%3=1 then 1 else 0)) 1
  obtain ⟨e,l⟩ := aux 1 (by omega) (by decide)
  change Pos B B C c at e
  unfold Pos at e
  have := Nat.mul_le_mul_right B (by omega : 1≤B)
  rw [Nat.one_mul] at this
  refine ⟨C,by rw [Nat.mul_assoc];omega,?_⟩
  intro x hx res
  have z := (aux x hx res).1
  unfold Pos at z
  omega
end Quaternary.Stride
