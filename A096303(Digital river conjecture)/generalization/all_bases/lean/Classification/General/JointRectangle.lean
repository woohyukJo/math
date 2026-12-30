import Classification.General.JointBridge
import Classification.General.PrefixWindow

/-! A full terminal window for every label at the last fast cell.
Choose its position after fixing the bounds on the lead and overshoot. -/
namespace Classification.General

variable {b e m α M P Y N T W : Nat} {A : Int}

def InWindow (T W τ w : Nat) : Prop := 1 ≤ τ ∧ τ ≤ T ∧ w ≤ W

theorem enumerate_window (T W : Nat) :
    ∃ (M : Nat) (τ w : Fin M → Nat), ∀ t v,
      (∃ i, τ i = t ∧ w i = v) ↔ InWindow T W t v := by
  let pairs := (List.range T).flatMap fun t => (List.range (W+1)).map fun v => (t+1,v)
  refine ⟨pairs.length, fun i => (pairs.get i).1, fun i => (pairs.get i).2, ?_⟩
  intro t v
  have he : (t,v) ∈ pairs ↔ InWindow T W t v := by
    simp only [pairs,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq,InWindow]
    constructor
    · rintro ⟨u,hu,l,hl,rfl,rfl⟩
      omega
    · rintro ⟨ht,ht',hv⟩
      exact ⟨t-1,by omega,v,by omega,by omega,rfl⟩
  rw [← he]
  constructor
  · rintro ⟨i,rfl,rfl⟩
    exact pairs.get_mem i
  · intro h
    obtain ⟨i,hi⟩ := List.get_of_mem h
    exact ⟨i,congrArg Prod.fst hi,congrArg Prod.snd hi⟩

/-- Every entry has a small correction to the same number of iterations. -/
def AllLabels (b e P Y T W N m : Nat) (A : Int) : Prop :=
  ∃ (M : Nat) (τ w k z : Fin M → Nat),
    (∀ t v, (∃ i, τ i = t ∧ w i = v) ↔ InWindow T W t v) ∧
    (∀ i, 1 ≤ k i ∧ k i ≤ m) ∧ JointWindow b e P Y N m A τ w k z

/-- FastPlacement §3 with the logarithmic scale expressed using two
integer powers. The error term is below b^(h-a-L) for every fixed L.
The common time N is independent of the desired precision. -/
theorem joint_rectangle {l r q : Nat}
    (hb : 3 ≤ b) (e T W j a : Nat) (A : Int) (hD : b-1 = 2^α*m)
    (hm : m%2 = 1) (hl : 0 < l) (hlr : l < r) (hrq : r ≤ q) :
    ∃ N : Nat, ∀ N₀ L : Nat, ∃ H0 : Nat, ∀ h : Nat, H0 ≤ h →
      ∃ t n X : Nat, b^t ≤ h ∧ h < b^(t+1) ∧ N₀ < n ∧ l*t < q*n ∧ q*n < r*t ∧
        a+L ≤ h ∧ j*b^(h-a) < X ∧ (X-j*b^(h-a))*b^L < b^(h-a) ∧
        FreeSquare b e n X A ∧ AllLabels b e (b^n) X T W N m A := by
  obtain ⟨M,τ,w,mem⟩ := enumerate_window T W
  let p := T+4*M+4
  have hb2 : 2 ≤ b := by omega
  have plenty := pow_grows hb2 p
  have ht (i) : 1 ≤ τ i ∧ τ i+4*M+4 ≤ b^p := by
    obtain ⟨h, h',_⟩ := (mem (τ i) (w i)).mp ⟨i,rfl,rfl⟩
    unfold p at *
    omega
  obtain ⟨S0,window⟩ := paired_prefix_window hb hl hlr hrq
  obtain ⟨k,d0,Λ,E,σ,N',bk,hs,hd,hmod,hpad,bridge⟩ :=
    joint_bridge hb e A hD hm S0 (digits b j) (by unfold p at *; omega : 4*M+4 ≤ b^p) ht w
  obtain ⟨low,pos,_,choose⟩ :=
    window σ (by omega) Λ E hmod d0 j a (d0-e) A hd hpad
  refine ⟨bridgeLength b α M p m,?_⟩
  intro N₀ L
  obtain ⟨H0,place⟩ := choose (N₀+N') L
  refine ⟨H0,?_⟩
  intro h hh
  obtain ⟨t,n,U,V,θ,ht₁,ht₂,hn,left,right,hE,hu,hu',hv,hv',hV,hθ,bal,margin,loc,er⟩ :=
    place h hh
  have he : e + digits b V = d0 := by omega
  obtain ⟨z,join⟩ := bridge n U V θ (by omega) hE hu hu' hv hv' he hθ bal
  let X := V*b^θ*b^(n+n)
  have pos' := Nat.mul_pos pos (Nat.pow_pos (n:=θ+n+n) (by omega : 0 < b))
  have room : b^(n+n) ≤ X := Nat.le_mul_of_pos_left _ (Nat.mul_pos hv (Nat.pow_pos (by omega)))
  obtain ⟨d,hc,before⟩ :=
    square_block_step hb2 hv hv' he hθ bal (j:=0) (by omega)
  refine ⟨t,n,X,ht₁,ht₂,by omega,left,right,by omega,by unfold X; omega,?_,
    ⟨room,d,by simpa using hc,by simpa [X] using before⟩,⟨M,τ,w,k,z,mem,bk,join⟩⟩
  unfold X
  rw [loc, Nat.add_sub_cancel_left]
  exact er

end Classification.General
