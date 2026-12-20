import Quaternary.Stride.Sets
import Quaternary.Stride.Rev
namespace Quaternary.Stride

def Cycle (H U N : Nat) := ∀ c, Covers H U 0 0 c 0 N

def PowerCycle (H U N : Nat) := Cycle H U N ∧ Covers H U 1 1 0 0 N

def Orbit (H U e c a N : Nat) (allow : Nat → Nat → Prop) :=
  ∃ f : Nat → Nat → Prop, ∀ i, a≤i →
    (∀ x ≤ H, f i x) ∧ (∀ x, f i x → x ≤ U) ∧
    (∀ x, f i x → allow i x → f (i+1) (F x+e-(rho i+c))) ∧
    (i%N=0 → ∀ x, f i x → x≤H)

def Late (H U a : Nat) := ∃ N, Orbit H U 1 0 a N (fun _ _ => True)
def Fwd (H U : Nat) := ∀ e≤1, ∀ c, ∃ N, Orbit H U e c 0 N (fun i x => c<e → Slow i x)

theorem repeatCycle {H U p : Nat} (hp : 1≤p) (cy : Cycle H U (L p))
    (e c a : Nat) (allow : Nat → Nat → Prop)
    (pos : ∀ i, a ≤ i → c+s (i/L p)<e →
      e=c+s (i/L p)+1 ∧ Covers H U 1 1 0 0 (L p) ∧
      ∀ x, allow i x → Slow (i%L p) x) :
    Orbit H U e c a (L p) allow := by
  let N := L p
  have np : 0<N := lenPos hp
  let cost := fun q => c+s q
  have family (q : Nat) : ∃ f : Nat → Nat → Prop,
      (∀ i≤N, ∀ x≤H, f i x) ∧ (∀ i≤N, ∀ x, f i x → x≤U) ∧
      (∀ x, f N x → x≤H) ∧
      ∀ i<N, ∀ x, f i x → (cost q<e → Slow i x) →
        (cost q<e → e=cost q+1 ∧ Covers H U 1 1 0 0 N) →
        f (i+1) (F x+e-(rho i+cost q)) := by
    by_cases h : cost q<e ∧ Covers H U 1 1 0 0 N
    · obtain ⟨f,l,u,d,t⟩ := h.2
      simp only [Nat.zero_add] at l u d t
      refine ⟨f,fun i hi => l i (by omega) hi,fun i hi => u i (by omega) hi,d,?_⟩
      intro i hi x hx slow defn
      have p := (defn h.1).1
      rw [show F x+e-(rho i+cost q)=F x+1-(rho i+0) by omega]
      exact t i (by omega) hi x hx (by simpa [eligible] using slow h.1)
    obtain ⟨f,l,u,d,t⟩ := cy (cost q-e)
    simp only [Nat.zero_add] at l u d t
    refine ⟨f,fun i hi => l i (by omega) hi,fun i hi => u i (by omega) hi,d,?_⟩
    intro i hi x hx _ defn
    have ge : e≤cost q := by
      by_cases l : cost q<e
      · exact (h ⟨l,(defn l).2⟩).elim
      omega
    rw [show F x+e-(rho i+cost q)=F x+0-(rho i+(cost q-e)) by omega]
    exact t i (by omega) hi x hx rfl
  let f (q : Nat) := Classical.choose (family q)
  have spec (q : Nat) := Classical.choose_spec (family q)
  refine ⟨fun i x => f (i/N) (i%N) x ∧ (i%N=0 → x≤H),?_⟩
  intro i hi
  have t := spec (i/N)
  have m := Nat.mod_lt i np
  refine ⟨fun x hx => ⟨t.1 _ (Nat.le_of_lt m) _ hx,fun _ => hx⟩,
    fun x hx => t.2.1 _ (Nat.le_of_lt m) _ hx.1,?_,fun z x hx => hx.2 z⟩
  intro x hx al
  have l := t.2.2.2 (i%N) m x hx.1 (fun l => (pos i hi l).2.2 _ al)
    (fun l => ⟨(pos i hi l).1,(pos i hi l).2.1⟩)
  have d := splitRhoDiv i p hp
  change rho i=s (i/N)+rho (i%N) at d
  rw [show rho (i%N)+cost (i/N)=rho i+c by unfold cost;omega] at l
  by_cases last : i%N+1=N
  · rw [last] at l
    have u := t.2.2.1 _ l
    exact ⟨(spec ((i+1)/N)).1 _ (Nat.le_of_lt (Nat.mod_lt _ np)) _ u,fun _ => u⟩
  have dv : (i+1)/N=i/N := by
    have m' := Nat.div_add_mod i N
    apply Nat.le_antisymm _ ((Nat.le_div_iff_mul_le np).mpr (by rw [Nat.mul_comm];omega))
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul np).mpr
    rw [Nat.succ_mul,Nat.mul_comm (i/N)]
    omega
  have r : (i+1)%N=i%N+1 := by
    rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : i%N+1<N)]
  refine ⟨?_,fun z => by rw [r] at z;omega⟩
  rw [dv,r]
  exact l

theorem lateCycle {H U p : Nat} (hp : 1≤p) (cy : Cycle H U (L p)) : Late H U (L p) := by
  refine ⟨_,repeatCycle hp cy 1 0 _ _ ?_⟩
  intro i hi l
  have := s_pos (i/L p) ((Nat.le_div_iff_mul_le (lenPos hp)).mpr (by simpa using hi))
  omega

theorem unrestricted {H U p : Nat} (hp : 1≤p) (cy : Cycle H U (L p)) (c : Nat) :
    Orbit H U 0 c 0 (L p) (fun _ _ => True) :=
  repeatCycle hp cy 0 c _ _ (by intro i hi l;omega)

theorem full {H U p : Nat} (hp : 1≤p) (cy : PowerCycle H U (L p)) : Fwd H U := by
  intro e he c
  refine ⟨_,repeatCycle hp cy.1 e c _ _ ?_⟩
  intro i _ l
  have t : i<L p := by
    by_cases u : i<L p
    · exact u
    have := s_pos (i/L p) ((Nat.le_div_iff_mul_le (lenPos hp)).mpr (by simpa using (show L p≤i by omega)))
    omega
  exact ⟨by omega,cy.2,fun x h => by rw [Nat.mod_eq_of_lt t];exact h (by omega)⟩
end Quaternary.Stride
