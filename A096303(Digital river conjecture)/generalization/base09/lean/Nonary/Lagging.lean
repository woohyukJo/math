import Nonary.GapTable
namespace Nonary

/-- Only the final visit inside the interval matters. Before it the state
    is set to −1, so entering from that part counts as another restart. -/
structure Lagging (B : Nat) (v : Nat → Int) : Prop where
  below : ∀ i ≤ B, v i < i
  aligned : ∀ i ≤ B, 0 ≤ v i → Aligned i (v i)
  restart : ∀ i < B, v i < 0 → v (i+1) ≤ 19200
  step : ∀ i < B, 0 ≤ v i → v (i+1)+s i = (F (v i).toNat:Int)+1

theorem censor {B m : Nat} (eq : B=8*9^m) {v : Nat → Int} (h : Diag v 0 B)
    (al : ∀ i ≤ B, Aligned i (v i)) (r : ∀ i<B, v i < 0 ∨ (B:Int) ≤ v i → v (i+1) ≤ 19200)
    (last : v B < B) : ∃ w, Lagging B w ∧ w B=v B := by
  classical
  let keep := fun i => ∀ j, i ≤ j → j ≤ B → v j < B
  let w := fun i => if keep i then v i else (-1:Int)
  have eqv (i : Nat) (hi : 0 ≤ w i) : keep i ∧ w i=v i := by
    unfold w at *
    split at hi
    next h => exact ⟨h,if_pos h⟩
    omega
  have endpt : keep B := fun j l u => by rw [show j=B by omega];exact last
  refine ⟨w,⟨?_,?_,?_,?_⟩,by unfold w; rw [if_pos endpt]⟩
  · intro i hi
    by_cases l : w i < i
    · exact l
    obtain ⟨b,e⟩ := eqv i (by omega)
    obtain ⟨j,u,a,g⟩ := forced (v := v) (m := m) (d := 8) eq (by decide)
      (fun t _ => h t (by omega)) hi (Or.inr (al i hi)) (by omega)
    have := b j u a
    omega
  · intro i hi p
    rw [(eqv i p).2]
    exact al _ hi
  · intro i hi p
    unfold w at *
    split
    next b =>
      apply r i hi
      by_cases above : (B:Int) ≤ v i
      · exact Or.inr above
      have k : keep i := by
        intro j hj u
        by_cases e : j=i
        · subst j;omega
        exact b j (by omega) u
      rw [if_pos k] at p
      exact .inl p
    omega
  intro i hi p
  obtain ⟨b,e⟩ := eqv i p
  have t : keep (i+1) := fun j l u => b j (by omega) u
  rw [e]
  unfold w
  rw [if_pos t]
  exact h _ (by omega) hi (by omega) (b i (by omega) (by omega))

theorem lagStart {B : Nat} {v : Nat → Int} (p : Lagging B v) (hb : 9^10 ≤ B) :
    v (9^10) ≤ ((9^10 : Nat):Int)-8501 := by
  let P := 9^9
  have b : 9^10 = 8*P+P := by unfold P;decide
  have h : Lag 9 (fun i => v (8*P+i)-(8*P:Nat)) := by
    constructor
    · intro i hi
      change i ≤ P at hi
      have := p.below (8*P+i) (by omega)
      omega
    · intro i hi l
      change i < P at hi
      have a := p.below (8*P+i) (by omega)
      have t := p.step (8*P+i) (by omega) (by omega)
      let z := (v (8*P+i)-(8*P:Nat)).toNat
      have d := s_prefix 8 9 z (by change _ < P;unfold z; omega)
      change s (8*P+z)=_ at d
      rw [show 8*P+z=(v (8*P+i)).toNat by unfold z;omega] at d
      have e := s_prefix 8 9 i hi
      change s (8*P+i)=_ at e
      rw [← Nat.add_assoc]
      unfold F at *
      unfold z at *
      omega
    · intro i hi l
      change i < P at hi
      rw [← Nat.add_assoc]
      have u := s_le_of_lt_pow 9 _ hi
      by_cases n : v (8*P+i)<0
      · have := p.restart (8*P+i) (by omega) n
        unfold P at *
        omega
      have t := p.step (8*P+i) (by omega) (by omega)
      have d := digitUnder (d := 8) (k := 9) (x := (v (8*P+i)).toNat) (by decide)
        (by change _ < 8*P;unfold P at *;omega)
      have e := s_prefix 8 9 i hi
      rw [small 8 (by decide)] at e
      change s (8*P+i)=_ at e
      unfold F at t
      omega
    intro i hi l
    change i≤P at hi
    obtain ⟨a,e⟩ := p.aligned (8*P+i) (by omega) (by omega)
    have d : Aligned i (v (8*P+i)-(8*P:Nat)) := ⟨a,by omega⟩
    exact d.mod l
  have a := cap (by decide) h
  change 18*(v (8*P+P)-(8*P:Nat)) ≤ 17*(P:Int) at a
  rw [← b] at a
  unfold P at a
  omega

end Nonary
