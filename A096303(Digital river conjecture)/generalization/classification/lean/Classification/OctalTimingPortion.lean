import Classification.OctalTimingReach

namespace Classification.Octal.Timing
open GateBound Clock Envelope Ascend

/-- Trace a nonnegative suffix back to the chosen boundary. If it
    started later, its first value came from a repeat or a sign change. -/
private theorem fromBoundary {h u r i j : Nat} {w : Int} (s : Scene h 2 3 u)
    (p : Run O h 5 u j r w) (lo : i≤j) (pos : 0≤w) :
    ∃ k x, i≤k ∧ (x≤7*h+5 ∨ k=i) ∧ Tagged 2 5 0 k x ∧ Path 5 k x j w.toNat := by
  induction p with
  | init =>
    exact ⟨0,_,lo,.inr (by omega),runTag s .init pos,.refl _ _⟩
  | @advance t n z prev ok lt ih =>
    have next : Run O h 5 u (t+1) n (trial O h 5 t z) := .advance prev ok lt
    by_cases edge : t+1=i
    · exact ⟨t+1,_,lo,.inr edge,runTag s next pos,.refl _ _⟩
    by_cases good : 0≤z
    · obtain ⟨k,x,l,b,g,q⟩ := ih (by omega) good
      refine ⟨k,x,l,b,g,q.trans (.step ?_ (.refl _ _))⟩
      rw [trial,if_pos good] at pos ⊢
      omega
    refine ⟨t+1,_,lo,.inl ?_,runTag s next pos,.refl _ _⟩
    rw [trial,if_neg good,show O.D=7 from rfl];omega
  | @repeatRow t n z prev ok big _ =>
    have next : Run O h 5 u t (n+1) (trial O h 5 t z-(8^h:Nat)) := .repeatRow prev ok big
    have b := (repeatSmall O (fits O s.setup) ok big).2.2.1
    change trial O h 5 t z-((8^h:Nat):Int)<((7*h+5:Nat):Int) at b
    exact ⟨t,_,lo,.inl (by omega),runTag s next pos,.refl _ _⟩

/-- A positive endpoint at Q already supplies an uninterrupted final
    portion. Tracing it backwards allows a large entry only at R itself,
    so the sparse-clock recovery hypothesis can be dropped. -/
theorem restart {h u r : Nat} {w : Int} (hh : 80≤h) (s : Scene h 2 3 u)
    (p : Run O h 5 u (8^(h-1)) r w) (pos : 0≤w) :
    ∃ i x, i≤7*8^(h-2) ∧ (x≤7*h+5 ∨ i=0) ∧ Tagged 2 4 0 i x ∧
      Path 4 i x (7*8^(h-2)) w.toNat := by
  have pow : 8^(h-1)=8*8^(h-2) := by
    rw [← Nat.pow_succ',show (h-2).succ=h-1 by omega]
  have big : 0<8^(h-2) := O.pow_pos _
  obtain ⟨k,x,lo,sz,tag,path⟩ := fromBoundary s p (by omega : 8^(h-2)≤8^(h-1)) pos
  have hi := Nat.le_of_eq pow
  have t := (shiftOne (c:=4) lo hi tag (fromPath path)).1
  have q := shiftExact (c:=4) lo hi path
  rw [show 8^(h-1)-8^(h-2)=7*8^(h-2) by omega] at q
  exact ⟨_,x,q.order,by omega,t,q⟩

end Classification.Octal.Timing
