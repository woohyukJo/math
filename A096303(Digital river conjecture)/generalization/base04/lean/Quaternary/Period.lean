import Quaternary.Seed0
import Quaternary.Seed1
import Quaternary.Seed2
import Quaternary.Pivot
namespace Quaternary

def Orbit (H U b c a : Nat) :=
  ∃ f : Nat → Nat → Prop, ∀ i, a ≤ i →
    (∀ x ≤ H, f i x) ∧ (∀ x, f i x → x ≤ U) ∧
    ∀ x, f i x → f (i+1) (F x+b-(s i+c))

def Fwd (H U : Nat) := ∀ c, Orbit H U 0 c 0
def Cycle (H U N : Nat) := ∀ c, Covers H U 0 c 0 N
def Late (H U a : Nat) := Orbit H U 1 0 a

theorem cycle40 : Cycle 40 276 256 := by
  intro c
  by_cases h : c<5
  · match c with
    | 0 => exact cover0
    | 1 => exact cover1
    | 2 => exact cover2
    | 3 => exact cover3
    | 4 => exact cover4
    | n+5 => omega
  refine ⟨fun _ x => x ≤ 40,fun _ _ _ _ l => l,fun _ _ _ _ l => by omega,fun _ l => l,?_⟩
  intro i _ _ x hx
  have r := lowMaxSpec hx (by decide)
  rw [show lowMax 40=45 by decide +kernel] at r
  omega

theorem cycleOrbit {H U p : Nat} (cy : Cycle H U (4^p)) (b c a : Nat)
    (ha : ∀ i, a ≤ i → b ≤ s (i/4^p)) : Orbit H U b c a := by
  let N := 4^p
  let f (i : Nat) := Classical.choose (cy (c+s (i/N)-b))
  have spec (i : Nat) := Classical.choose_spec (cy (c+s (i/N)-b))
  have np : 0<N := Nat.pow_pos (by decide)
  refine ⟨fun i => f i (i%N),?_⟩
  intro i hi
  have h := spec i
  have m := Nat.mod_lt i np
  refine ⟨h.1 (i%N) (by omega) (by omega),h.2.1 (i%N) (by omega) (by omega),?_⟩
  intro x hx
  have l := h.2.2.2 (i%N) (by omega) (by omega) x hx
  have e := s_prefix (i/N) p (i%N) m
  change s (i/N*N+i%N)=s (i/N)+s (i%N) at e
  rw [Nat.mul_comm,Nat.div_add_mod] at e
  have hcost := ha i hi
  change b ≤ s (i/N) at hcost
  rw [show F x+0-(s (i%N)+(c+s (i/N)-b))=F x+b-(s i+c) by omega] at l
  by_cases last : i%N+1=N
  · rw [last] at l
    have endpt : ∀ x, f i (0+N) x → x ≤ H := h.2.2.1
    rw [Nat.zero_add] at endpt
    have := endpt _ l
    exact (spec (i+1)).1 ((i+1)%N) (by omega)
      (Nat.le_of_lt (by rw [Nat.zero_add]; exact Nat.mod_lt _ np)) _ this
  have d : (i+1)/N=i/N := by
    have e1 := Nat.div_add_mod i N

    apply Nat.le_antisymm _ ((Nat.le_div_iff_mul_le np).mpr (by rw [Nat.mul_comm]; omega))
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul np).mpr
    rw [Nat.succ_mul,Nat.mul_comm (i/N)]
    omega
  have r : (i+1)%N=i%N+1 := by
    rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : i%N+1<N)]
  dsimp only [f]
  rw [d,r]
  exact l

theorem lateCycle {H U p : Nat} (cy : Cycle H U (4^p)) (c : Nat) : Orbit H U 1 c (4^p) := by
  apply cycleOrbit cy
  intro i hi
  exact s_pos _ ((Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by simpa using hi))

theorem lateSeed {H a : Nat} (hH : H ≤ 40) (ha : a ≤ 256)
    (h : Covers H 276 1 0 a (256-a)) : Late H 276 a := by
  obtain ⟨f,fl,fu,fr,fs⟩ := h
  obtain ⟨g,hg⟩ := lateCycle (p := 4) cycle40 0
  refine ⟨fun i => if i < 256 then f i else g i,?_⟩
  intro i hi
  dsimp only
  by_cases l : i < 256
  · rw [if_pos l]
    refine ⟨fl i hi (by omega),fu i hi (by omega),?_⟩
    intro x hx
    have t := fs i hi (by omega) x hx
    split
    · exact t
    have j : i+1 = a+(256-a) := by omega
    rw [j] at t
    exact (hg (i+1) (by change 256 ≤ _; omega)).1 _ (Nat.le_trans (fr _ t) hH)
  rw [if_neg l,if_neg (by omega : ¬i+1<256)]
  have b := hg i (by change 256 ≤ i; omega)
  exact ⟨fun x hx => b.1 x (by omega),b.2⟩

theorem late40 : Late 40 276 64 := lateSeed (by decide) (by decide) cover5

theorem cycle96 : Cycle 96 276 1024 := by
  intro c
  by_cases h : c<7
  · match c with
    | 0 => exact cover6
    | 1 => exact cover7
    | 2 => exact cover8
    | 3 => exact cover9
    | 4 => exact cover10
    | 5 => exact cover11
    | 6 => exact cover12
    | n+7 => omega
  refine ⟨fun _ x => x ≤ 96,fun _ _ _ _ l => l,fun _ _ _ _ l => by omega,fun _ l => l,?_⟩
  intro i _ _ x hx
  have r := highSpec hx (by decide)
  rw [show high 96=103 by decide +kernel] at r
  omega

theorem late96 : Late 96 276 1024 := lateCycle (p := 5) cycle96 0
end Quaternary
