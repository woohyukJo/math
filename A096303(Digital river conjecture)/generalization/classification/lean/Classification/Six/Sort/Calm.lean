import Classification.Six.Sort.Repeat

namespace Classification.Six.Sort
open Clock

variable {h c p i j x y : Nat} {w z : Int} {f : Nat → Nat}

def Small (h c i : Nat) (w : Int) :=
  0≤w → ∃ k x, OnTime h c k ∧ x≤floor h ∧ Tagged 2 c 0 k x ∧ Track c 0 k x i w.toNat

theorem beginSmall (g : State h f c 2 i w) (ready : OnTime h c i) (lo : w.toNat≤floor h) :
    Small h c i w := by
  intro pos
  exact ⟨i,w.toNat,ready,lo,g.tag.tag pos,.start⟩

theorem nextSmall (s : Scale h f) (g : State h f c 2 i w)
    (ready : OnTime h c i) (low : Small h c i w) (lt : i<6^h) :
    ∃ z, State h f c 2 (i+1) z ∧ Walk h c i w (i+1) z ∧ Small h c (i+1) z := by
  let z := trial R h c i w
  have size := ample s
  by_cases good : 0≤w
  · obtain ⟨k,x,t,a,b,p⟩ := low good
    have eq : z=w+R.s w.toNat+(c:Nat)-R.s i := by
      unfold z;rw [trial,if_pos good]
    have path (high : 0≤z) : Track c 0 k x (i+1) z.toNat := by
      apply Track.step p (by omega)
      have := residue w.toNat
      have := residue i
      unfold phase;omega
    have lim : z<((6^h:Nat):Int) := by
      by_cases high : 0≤z
      · have := (bounded s g.coeff t lt a b (path high)).1;omega
      omega
    obtain ⟨h',q⟩ := advancing s g lt lim
    exact ⟨z,h',q,fun high => ⟨k,x,t,a,b,path high⟩⟩
  have := gain g
  have cap : z.toNat≤floor h := by unfold z;omega
  obtain ⟨h',q⟩ := advancing s g lt (by change z<((6^h:Nat):Int);omega)
  exact ⟨z,h',q,beginSmall h' (by unfold OnTime at *;omega) cap⟩

theorem finishSmall {i : Nat} {w : Int} (s : Scale h f) (g : State h f c 2 i w)
    (ready : OnTime h c i) (low : Small h c i w) :
    ∃ z, State h f c 2 (6^h) z ∧ Walk h c i w (6^h) z ∧ z.toNat≤floor h := by
  by_cases e : i=6^h
  · subst i
    refine ⟨w,g,Walk.refl _ _ _ _,?_⟩
    by_cases pos : 0≤w
    · obtain ⟨k,x,t,a,b,p⟩ := low pos
      exact (bounded s g.coeff t (Nat.le_refl _) a b p).2 rfl
    omega
  have lt : i<6^h := by have := g.time;omega
  obtain ⟨z,h',r,b⟩ := nextSmall s g ready low lt
  obtain ⟨v,t,q,lim⟩ := finishSmall s h' (by unfold OnTime at *;omega) b
  exact ⟨v,t,r.trans q,lim⟩
termination_by 6^h-i
decreasing_by omega

/-- At coefficient one the small phase is stable from any clock.
    A phase-A start first forces an exit to this same phase. -/
theorem one (s : Scale h f) (g : State h f 1 p 0 w) (entry : p=2 → w.toNat≤floor h) :
    ∃ z, State h f 1 2 (6^h) z ∧ Walk h 1 0 w (6^h) z ∧ z.toNat≤floor h := by
  rcases g.tag.1.symm with e|e
  · subst p
    exact finishSmall s g (.inl rfl) (beginSmall g (.inl rfl) (entry rfl))
  subst p
  obtain ⟨j,⟨_,x,lo,h',path⟩,_⟩ := firstReset s g (by unfold Mode;decide)
  have b : (x:Nat)≤floor h := by have := ample s;omega
  obtain ⟨z,v,r,cap⟩ := finishSmall s h' (.inl rfl) (beginSmall h' (.inl rfl) b)
  exact ⟨z,v,path.trans r,cap⟩

end Classification.Six.Sort
