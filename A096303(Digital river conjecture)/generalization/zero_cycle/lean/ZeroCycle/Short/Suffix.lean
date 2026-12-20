import ZeroCycle.Short.Stage
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

variable {R} {k M U c l : Nat} {v : Nat → Int}

theorem Track.forced (h : R.Track k M U v) (eq : M=c*b^k)
    (hc : c≤D) (hl : l≤M) (p : (l:Int)≤v l) :
    ∃ i, l≤i ∧ i≤M ∧ (M:Int)≤v i :=
  R.force eq hc (fun i _ hi a => h.diag i hi a.1 a.2) (h.phase _ hl) hl p

theorem Track.suffix (h : R.Track k M U v) (eq : M=c*b^k)
    (hc : c≤D) (final : Inside v M M) :
    ∃ j, 1≤j ∧ j≤M ∧ (∀ i, j≤i → i≤M → Inside v M i) ∧
      v j≤((3*(D*k):Nat):Int) ∧ (k=R.k₀ → M=b^k → v j≤R.H) ∧
      R.Diagonal j M (fun i => (v i).toNat) ∧ R.InPhase j M (fun i => (v i).toNat) ∧
      ∀ i, j≤i → i≤M → (v i).toNat<i := by
  obtain ⟨j,_,hj,g,w⟩ := latest (Inside v M) (Nat.zero_le M) final
  have no (i : Nat) (a : j≤i) (u : i≤M) : v i<i := by
    by_cases yes : (i:Int)≤v i
    · obtain ⟨t,m,l,r⟩ := h.forced eq hc u yes
      have := (w t (by omega) l).2
      omega
    omega
  have pos : 1≤j := by have := no j (by omega) hj;have := (w _ (by omega) hj).1;omega
  have out := g.resolve_left (by omega)
  unfold Inside at out
  have re := h.restart (j-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel pos] at re
  refine ⟨j,pos,hj,w,re.1,re.2,?_,?_,?_⟩
  · intro i a u
    have e := w i a (by omega)
    have t := h.diag i u e.1 e.2
    have := (w (i+1) (by omega) u).1
    dsimp only
    omega
  · intro i a u
    have := (w i a u).1
    rw [show ((v i).toNat:Int)=v i by omega]
    exact h.phase _ u
  intro i a u
  have := no i a u
  omega

theorem Track.single (h : R.Track k M U v) (eq : M=b^k) (hk : 5≤k)
    (small : k=R.k₀) : v M=M ∨ v M≤R.H := by
  by_cases inside : Inside v M M
  · obtain ⟨j,_,a,_,_,f,g,p,t⟩ := h.suffix (c:=1) (by rw [Nat.one_mul,eq])
      R.dPos inside
    have bnd := R.longLag (n:=k) g p (by have := f small eq;omega) (.inl t) a (by omega)
    have := bnd.2 eq
    omega
  unfold Inside at inside
  have := h.last
  omega

theorem Track.intermediate (h : R.Track k M U v) (eq : M=b^k)
    (hk : R.p₀≤k) (sz : 3*(D*k)=R.trapH) : v M=M ∨ v M≤R.P := by
  by_cases inside : Inside v M M
  · subst M
    obtain ⟨j,_,a,_,f,_,g,p,t⟩ := h.suffix (c:=1) (Nat.one_mul _).symm
      R.dPos inside
    have := R.trap hk a g p t (by omega)
    omega
  unfold Inside at inside
  have := h.last
  have q : 0<R.P := R.pow_pos _
  omega

end ZeroCycle.Short.Radix
