import Quaternary.Prefix
namespace Quaternary

theorem refl (x : Nat) : Meet x x := ⟨0,0,rfl⟩
theorem Meet.symm {a b : Nat} (h : Meet a b) : Meet b a := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨j,i,e.symm⟩

theorem Meet.trans {a b c : Nat} (f : Meet a b) (g : Meet b c) : Meet a c := by
  obtain ⟨i,j,p⟩ := f
  obtain ⟨u,v,q⟩ := g
  exact ⟨i+u,v+j,by rw [iter_add,iter_add F v,p,← q,← iter_add,← iter_add,Nat.add_comm j u]⟩

theorem collide {a b r i j : Nat} (p : Meet a (X r+i)) (q : Meet b (X r+j))
    (e : i=j) : Meet a b := by subst j;exact p.trans q.symm

theorem pigeonhole (a b c d : Nat) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    Meet a b ∨ Meet a c ∨ Meet a d ∨ Meet b c ∨ Meet b d ∨ Meet c d := by
  let r := a+b+c+d
  obtain ⟨i,l,p⟩ := coversScale r a ha (by unfold r;omega)
  obtain ⟨j,m,q⟩ := coversScale r b hb (by unfold r;omega)
  obtain ⟨k,n,u⟩ := coversScale r c hc (by unfold r;omega)
  obtain ⟨w,o,v⟩ := coversScale r d hd (by unfold r;omega)
  rcases (show i=j ∨ i=k ∨ i=w ∨ j=k ∨ j=w ∨ k=w by omega) with e|e|e|e|e|e
  · exact .inl (collide p q e)
  · exact .inr (.inl (collide p u e))
  · exact .inr (.inr (.inl (collide p v e)))
  · exact .inr (.inr (.inr (.inl (collide q u e))))
  · exact .inr (.inr (.inr (.inr (.inl (collide q v e)))))
  exact .inr (.inr (.inr (.inr (.inr (collide u v e)))))

theorem threeCover : ThreeCover := by
  classical
  by_cases e : ∃ c, 0<c ∧ ¬Meet c 1 ∧ ¬Meet c 3
  · obtain ⟨c,hc,f,g⟩ := e
    refine ⟨1,3,c,by decide,by decide,hc,?_⟩
    intro x hx
    rcases pigeonhole x 1 3 c hx (by decide) (by decide) hc with h|h|h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact (lower h).elim
    · exact (f h.symm).elim
    exact (g h.symm).elim
  refine ⟨1,3,1,by decide,by decide,by decide,?_⟩
  intro x hx
  by_cases p : Meet x 1
  · exact .inl p
  by_cases q : Meet x 3
  · exact .inr (.inl q)
  exact (e ⟨x,hx,p,q⟩).elim

theorem twoMeet {a b : Nat} (ha : 0<a) (hb : 0<b) (ma : a%3≠0) (mb : b%3≠0)
    (h : TwoCover) : Meet a b := by
  obtain ⟨u,v,_,_,t⟩ := h
  have eq (x : Nat) (hx : Meet 3 x) : x%3=0 := (sameMod hx).mp rfl
  rcases t 3 (by decide) with p|q
  · have l := (t a ha).resolve_left (fun f => ma ((sameMod f).mpr (eq u p)))
    have r := (t b hb).resolve_left (fun f => mb ((sameMod f).mpr (eq u p)))
    exact l.trans r.symm
  have l := (t a ha).resolve_right (fun f => ma ((sameMod f).mpr (eq v q)))
  have r := (t b hb).resolve_right (fun f => mb ((sameMod f).mpr (eq v q)))
  exact l.trans r.symm

theorem pairCover {r : Nat} (pair : Meet (X r) (X r+1)) (x : Nat) (hx : 0<x) (hu : x ≤ r) :
    Meet x (X r) ∨ Meet x (X r+2) := by
  obtain ⟨i,hi,g⟩ := coversScale r x hx hu
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with h | h | h
  · subst i;exact .inl g
  · subst i;exact .inl (g.trans pair.symm)
  subst i;exact .inr g

/-- At any fixed scale the first pair has the two nonzero labels. -/
theorem allPairs (h : TwoCover) (r : Nat) : Meet (X r) (X r+1) := by
  have := Xmod r
  exact twoMeet (by omega) (by omega) (by omega) (by omega) h

theorem pairCriterion :
    TwoCover ↔ ∀ n : Nat, ∃ r ≥ n, Meet (X r) (X r+1) := by
  constructor
  · intro h n
    exact ⟨n,Nat.le_refl _,allPairs h n⟩
  intro h
  refine ⟨1,3,by decide,by decide,?_⟩
  intro x hx
  obtain ⟨r,hr,p⟩ := h (x+3)
  have a := pairCover p 1 (by decide) (by omega)
  have b := pairCover p 3 (by decide) (by omega)
  have t := Xmod r
  have l := a.resolve_right (fun g => by have := sameMod g;omega)
  have u := b.resolve_left (fun g => by have := sameMod g;omega)
  rcases pairCover p x hx (by omega) with f|f
  · exact .inl (f.trans l.symm)
  exact .inr (f.trans u.symm)

end Quaternary
