import Quaternary.Stride.Periodic
import Quaternary.Stride.Pivot
import Quaternary.Stride.Seed0
import Quaternary.Stride.Seed1
import Quaternary.Stride.Seed2
namespace Quaternary.Stride

theorem cycle40 : Cycle 40 69 (L 4) := by
  intro c
  by_cases h : c<5
  · match c with
    | 0 => exact cover0
    | 1 => exact cover1
    | 2 => exact cover2
    | 3 => exact cover3
    | 4 => exact cover4
    | n+5 => omega
  refine ⟨fun _ x => x≤40,fun _ _ _ _ h => h,fun _ _ _ _ h => by omega,fun _ h => h,?_⟩
  intro i _ _ x hx _
  have t := lowMaxSpec hx (by decide)
  rw [show lowMax 40=45 by decide +kernel] at t
  omega

theorem cycle96 : PowerCycle 96 324 (L 6) := by
  refine ⟨?_,cover12⟩
  intro c
  by_cases h : c<7
  · match c with
    | 0 => exact cover5
    | 1 => exact cover6
    | 2 => exact cover7
    | 3 => exact cover8
    | 4 => exact cover9
    | 5 => exact cover10
    | 6 => exact cover11
    | n+7 => omega
  refine ⟨fun _ x => x≤96,fun _ _ _ _ h => h,fun _ _ _ _ h => by omega,fun _ h => h,?_⟩
  intro i _ _ x hx _
  have t := highSpec hx (by decide)
  rw [show high 96=103 by decide +kernel] at t
  omega

theorem late24 : Late 24 69 64 := by
  obtain ⟨f,l,u,stop,t⟩ := cover13
  obtain ⟨N,g,h⟩ := lateCycle (p:=4) (by decide) cycle40
  -- A modulus larger than the finite prefix avoids any artificial return.
  refine ⟨0,fun i => if i<128 then f i else g i,?_⟩
  intro i hi
  dsimp only
  by_cases a : i<128
  · rw [if_pos a]
    refine ⟨l i hi (by omega),u i hi (by omega),?_,by simp;omega⟩
    intro x hx _
    have m := t i hi a x hx rfl
    split
    · exact m
    have e : i+1=128 := by omega
    rw [e] at m
    have r := stop _ m
    exact (h (i+1) (by change 128≤_;omega)).1 _ (by omega)
  rw [if_neg a,if_neg (by omega : ¬i+1<128)]
  have r := h i (by change 128≤_;omega)
  exact ⟨fun x l => r.1 _ (by omega),r.2.1,r.2.2.1,by simp;omega⟩

theorem closeCycle {H u j : Nat} (h : Fwd H (4^u)) (hu : 1≤u) (hj : 2*u+3≤j) :
    PowerCycle H (4^u) (L j) := by
  have make (e c : Nat) (he : e≤1) (mode : Nat)
      (ready : ∀ i x, eligible mode i x=true → c<e → Slow i x) :
      Covers H (4^u) mode e c 0 (L j) := by
    obtain ⟨_,f,hf⟩ := h e he c
    refine ⟨fun i x => f i x ∧ x ≤ H+(L j-i),?_,?_,?_,?_⟩
    · exact fun i hi _ x hx => ⟨(hf i hi).1 _ hx,by omega⟩
    · exact fun i hi _ x hx => (hf i hi).2.1 _ hx.1
    · intro x hx;have := hx.2;omega
    intro i hi m x hx el
    rw [Nat.zero_add] at m
    have a := hf i hi
    have d := a.2.1 x hx.1
    have t := a.2.2.1 x hx.1 (ready i x el)
    refine ⟨t,?_⟩
    have w := (hf (i+1) (by omega)).2.1 _ t
    by_cases l : L j-1-i ≤ 4^u
    · have q := grows u
      have r := rhoSmall (u+1) (L j-1-i) (by rw [Nat.pow_succ];omega)
      have s1 : s x≤3*u := by
        by_cases eq : x=4^u
        · rw [eq,powSum];omega
        exact s_le_of_lt_pow _ _ (by omega)
      have s2 := comp (by omega) m
      have := hx.2
      unfold F at *
      omega
    omega
  exact ⟨fun c => make 0 c (by decide) 0 (by intro i x _ h;omega),
    make 1 0 (by decide) 1 (by intro i x h _;simpa [eligible] using h)⟩

end Quaternary.Stride
