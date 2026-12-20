import Ternary.LateSeeds
namespace Ternary

theorem late48 : Late 48 93 200 := by
  obtain ⟨f,hf⟩ := lateCycle (p := 6) cycle48
  refine ⟨fun i => if i < 729 then packed seed48 (i-200) else f i,?_⟩
  intro i hi
  dsimp only
  by_cases sm : i < 729
  · have b := packedOk (by decide) seed48_ok (i-200) (by omega)
    rw [if_pos sm]
    refine ⟨b.1,b.2.1,?_⟩
    intro x hx
    have a := b.2.2 x hx
    rw [show 200+(i-200)=i by omega] at a
    split
    · rwa [show i+1-200=i-200+1 by omega]
    have h := (hf (i+1) (by change 729 ≤ _; omega)).1
    rw [show i-200+1=529 by omega,show packed seed48 529=48 by decide +kernel] at a
    omega
  rw [if_neg sm,if_neg (by omega : ¬i+1<729)]
  exact hf i (by change 729 ≤ i; omega)

theorem late24 : Late 24 93 100 := by
  obtain ⟨f,hf⟩ := lateCycle (p := 6) cycle48
  refine ⟨fun i => if i < 729 then packed seed24 (i-100) else f i,?_⟩
  intro i hi
  dsimp only
  by_cases sm : i < 729
  · have b := packedOk (by decide) seed24_ok (i-100) (by omega)
    rw [if_pos sm]
    refine ⟨b.1,b.2.1,?_⟩
    intro x hx
    have a := b.2.2 x hx
    rw [show 100+(i-100)=i by omega] at a
    split
    · rwa [show i+1-100=i-100+1 by omega]
    have h := (hf (i+1) (by change 729 ≤ _; omega)).1
    rw [show i-100+1=629 by omega,show packed seed24 629=24 by decide +kernel] at a
    omega
  rw [if_neg sm,if_neg (by omega : ¬i+1<729)]
  have a := hf i (by change 729 ≤ i; omega)
  exact ⟨by omega,a.2⟩

theorem late81 : Late 81 282 2187 := by
  apply lateCycle (p := 7)
  refine ⟨packed seed81,by decide +kernel,?_⟩
  intro i hi
  simpa using packedOk (by decide) seed81_ok i hi

theorem capLate (k : Nat) (hk : 8 ≤ k) :
    ∃ H U J, Late H U J ∧ 2*k+2 ≤ H ∧ 10*U ≤ 3^k ∧
      10*(2*k+3)*J ≤ 3*3^k ∧ J < 3^k := by
  by_cases tiny : k = 8
  · subst k
    exact ⟨_,_,_,late24,by decide,by decide,by decide,by decide⟩
  have h9 : 9 ≤ k := by omega
  by_cases s : k ≤ 23
  · have l : 10*(2*k+3)*200 ≤ 3*3^k := by
      clear s
      clear hk tiny
      induction h9 with
      | refl => decide
      | step _ ih => rw [Nat.pow_succ]; omega
    have b : 3^8 ≤ 3^k := Nat.pow_le_pow_right (by decide) hk
    exact ⟨_,_,_,late48,by omega,by omega,l,by omega⟩
  by_cases m : k ≤ 39
  · have b : 3^24 ≤ 3^k := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨_,_,_,late81,by omega,by omega,by omega,by omega⟩
  obtain ⟨a,b,c⟩ := exponent (2*k+2) (by omega)
  let p := a+1
  have hp : 4 ≤ p := by
    by_cases h : p ≤ 3
    · have r : 3^(a+1) ≤ 3^3 := Nat.pow_le_pow_right (by decide) h
      omega
    omega
  have h : 7*p+5 ≤ k := by
    unfold p
    by_cases h : a ≤ 4
    · omega
    have := lin25 a (by omega)
    omega
  have v : 3^(3*p+3) ≤ 3^k := Nat.pow_le_pow_right (by decide) (by omega)
  have u : 3^((p+3)+(6*p+2)) ≤ 3^k := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_add] at v
  rw [Nat.pow_add] at u
  have d : 10*(2*k+3) ≤ 3^(p+3) := by
    rw [Nat.pow_add]
    change 2*k+2 < 3^p at c
    omega
  have l := Nat.mul_le_mul_right (3^(6*p+2)) d
  have w : 3^(6*p+2+1) ≤ 3^k := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at w
  have := grows (6*p+2)
  exact ⟨_,_,_,latePower p hp,Nat.le_of_lt c,by omega,by omega,by omega⟩

end Ternary
