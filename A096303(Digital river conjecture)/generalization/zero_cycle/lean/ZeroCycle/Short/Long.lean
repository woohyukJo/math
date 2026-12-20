import ZeroCycle.Short.Cap
import ZeroCycle.Short.GapBound
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem exactMod {i j : Nat} (h : i≤j) : b^j%b^i=0 := by
  have e : b^j=b^i*b^(j-i) := by rw [← Nat.pow_add,Nat.add_sub_of_le h]
  rw [e,Nat.mul_mod_right]

theorem longFlow {H U p n l t c : Nat} {v : Nat → Nat} {flag : Bool}
    (cy : R.Cycle H U (b^p) flag)
    (h : R.Flow c l t v) (align : flag=true → R.Aligned c l t v)
    (init : v l≤H) (lt : l≤t) (hn : p≤n) :
    v t≤U ∧ (t=b^n → v t≤H) := by
  obtain ⟨f,hf⟩ := R.periodic cy 0 c 0 (fun _ _ => Nat.zero_le _)
  have run (i : Nat) (hi : l≤i) (u : i≤t) : f i (v i) := by
    induction hi with
    | refl => exact (hf _ (Nat.zero_le _)).1 _ init
    | @step i hi ih =>
      apply (hf i (Nat.zero_le _)).2.2.1 _ (ih (by omega))
      · intro e
        simpa using align e i hi (Nat.le_of_lt u)
      exact h _ hi u
  have a := run t lt (by omega)
  have d := hf t (by omega)
  exact ⟨d.2.1 _ a,fun e => d.2.2.2 (by rw [e];exact R.exactMod hn) _ a⟩

theorem longLag {n l t : Nat} {v : Nat → Nat}
    (h : R.Diagonal l t v) (al : R.InPhase l t v)
    (init : v l≤R.H) (kind : (∀ i, l≤i → i≤t → v i<i) ∨ (R.cutoff≤l ∧ v l≤D*R.p₀))
    (lt : l≤t) (hn : 4≤n) :
    v t≤2*R.B ∧ (t=b^n → v t≤R.H) := by
  by_cases early : t<b^4
  · have := R.lagWord h al init kind lt (Nat.le_of_lt early)
    have := R.pow_mono hn
    omega
  obtain ⟨f,hf⟩ := R.periodic R.Hcycle 1 0 (b^4) (by
    intro i hi
    exact R.s_pos _ ((Nat.le_div_iff_mul_le (R.pow_pos _)).mpr (by simpa using hi)))
  let j := max l (b^4)
  have j0 : b^4 ≤ j := Nat.le_max_right _ _
  have j1 : l≤j := Nat.le_max_left _ _
  have start : v j≤R.H := by
    by_cases e : b^4≤l
    · rwa [show j=l by unfold j;omega]
    rw [show j=b^4 by unfold j;omega]
    exact (R.lagWord (l:=l) (t:=b^4) (v:=v) (fun i h1 h2 => h i h1 (by omega))
      (fun i h1 h2 => al i h1 (by omega)) init
      (kind.imp_left (fun p i a d => p _ a (by omega))) (by omega) (by omega)).2 rfl
  have run (i : Nat) (hi : j≤i) (u : i≤t) : f i (v i) := by
    induction hi with
    | refl => exact (hf _ j0).1 _ start
    | @step i hi ih =>
      change j≤i at hi
      apply (hf i (by omega)).2.2.1 _ (ih (by omega))
      · intro _
        simpa using al i (by omega) (Nat.le_of_lt u)
      exact h i (by omega) u
  have a := run t (by unfold j;omega) (by omega)
  have d := hf t (by omega)
  exact ⟨d.2.1 _ a,fun e => d.2.2.2 (by rw [e];exact R.exactMod hn) _ a⟩

theorem latest (P : Nat → Prop) {l t : Nat} (lt : l≤t) (e : P t) :
    ∃ i, l≤i ∧ i≤t ∧ (i=l ∨ ¬P (i-1)) ∧ ∀ j, i≤j → j≤t → P j := by
  classical
  induction lt with
  | refl =>
    exact ⟨_,Nat.le_refl _,Nat.le_refl _,Or.inl rfl,fun j l u => by rw [show j=_ by exact Nat.le_antisymm u l]; exact e⟩
  | @step t h ih =>
    by_cases a : P t
    · obtain ⟨i,u,v,g,f⟩ := ih a
      refine ⟨i,u,by omega,g,?_⟩
      intro j hj u
      by_cases q : j=t+1
      · subst j; exact e
      exact f j hj (by omega)
    exact ⟨t+1,by change l≤t at h;omega,Nat.le_refl _,Or.inr (by simpa),fun j l u => by
      rw [show j=_ by exact Nat.le_antisymm u l];exact e⟩

end ZeroCycle.Short.Radix
