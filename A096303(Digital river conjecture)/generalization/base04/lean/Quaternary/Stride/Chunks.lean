import Quaternary.Stride.Core
namespace Quaternary.Stride
open Base

def Chunk (b H U a n stop start : Nat) :=
  ∃ f : Nat → Nat, f (a+n) = start ∧ f a = stop ∧
    ∀ i, a ≤ i → i < a+n → H ≤ f i ∧ f i ≤ U ∧
      ∀ x ≤ f (i+1), F x+b ≤ f i+rho i

theorem combineChunks {b H U a n m x y z : Nat}
    (l : Chunk b H U a n x y) (r : Chunk b H U (a+n) m y z) :
    Chunk b H U a (n+m) x z := by
  obtain ⟨f,hf,hx,fl⟩ := l
  obtain ⟨g,hg,hy,gr⟩ := r
  rw [← hf] at hy
  refine ⟨fun i => if i ≤ a+n then f i else g i,?_,by simp [hx],?_⟩
  · rw [← Nat.add_assoc]
    dsimp only
    split
    · rw [show a+n+m=a+n by omega,hy] at hg
      rwa [show a+n+m=a+n by omega]
    exact hg
  intro i hi hu
  dsimp only
  by_cases h : i < a+n
  · rw [if_pos (by omega : i ≤ a+n),if_pos (by omega : i+1 ≤ a+n)]
    exact fl i hi h
  rw [if_neg (by omega : ¬i+1 ≤ a+n)]
  have t := gr i (by omega) (by omega)
  by_cases e : i=a+n
  · subst i
    rw [if_pos (by omega : a+n ≤ a+n),← hy]
    exact t
  rw [if_neg (by omega : ¬i ≤ a+n)]
  exact t

def timeSum (n : Nat) := ds ((2*n)/64)+low ((2*n)%64)

theorem timeSum_eq (n : Nat) : timeSum n = rho n := by
  unfold timeSum
  rw [ds_eq,low_eq _ (by omega)]
  exact (split64 (2*n)).symm

def foldSteps (b H U a : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => if x > U then U+1 else foldSteps b H U a n (max H (high x+b-timeSum (a+n)))

theorem fromCalc (b H U a n y x : Nat) (h : foldSteps b H U a n x = y)
    (hy : y ≤ U) (hu : U < 65536) : Chunk b H U a n y x ∧ x ≤ U := by
  induction n generalizing x with
  | zero =>
    rw [foldSteps] at h
    exact ⟨⟨fun _ => x,rfl,h,by intro i hi e; omega⟩,by omega⟩
  | succ n ih =>
    rw [foldSteps] at h
    split at h
    · omega
    rename_i hx
    obtain ⟨l,hz⟩ := ih _ h
    refine ⟨combineChunks l (m := 1) ?_,by omega⟩
    let v := max H (high x+b-timeSum (a+n))
    refine ⟨fun i => if i=a+n then v else x,by simp,by simp [v],?_⟩
    intro i hi e
    rw [show i=a+n by omega]
    simp only [v,if_pos,show ¬(a+n+1=a+n) by omega,if_neg,if_false]
    refine ⟨by omega,hz,?_⟩
    intro w hw
    have := highSpec hw (by omega)
    rw [timeSum_eq]
    omega

end Quaternary.Stride
