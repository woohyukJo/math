import Nonary.Forward
import Nonary.Large
namespace Nonary

def AlignedLate (H U a : Nat) :=
  ∃ f : Nat → Nat → Prop, ∀ i, a ≤ i →
    (∀ x ≤ H, f i x) ∧ (∀ x, f i x → x ≤ U) ∧
    ∀ x, f i x → x%8=i%8 → f (i+1) (F x+1-s i)

theorem weaken {H U a : Nat} (h : Late H U a) : AlignedLate H U a := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,fun i hi => ⟨(hf i hi).1,(hf i hi).2.1,fun x hx _ => (hf i hi).2.2 _ hx⟩⟩

theorem late100 : ∃ f : Nat → Nat → Prop,
    (∀ x ≤ 99, f 100 x) ∧ (∀ i, 100 ≤ i →
    (∀ x ≤ 80, f i x) ∧ (∀ x, f i x → x ≤ 843) ∧
    ∀ x, f i x → x%8=i%8 → f (i+1) (F x+1-s i)) := by
  obtain ⟨f,u,e,b⟩ := env1
  obtain ⟨g,hg⟩ := late192
  refine ⟨fun i x => if i<6561 then x ≤ f i else g i x,?_,?_⟩
  · intro x hx
    simp [u,hx]
  intro i hi
  dsimp only
  by_cases low : i<6561
  · have h := b i hi low
    simp only [if_pos low]
    refine ⟨fun x hx => by omega,fun x hx => by omega,?_⟩
    intro x hx align
    have q := stepCheck_ok (by decide) h.1 h.2.1 h.2.2 x hx (by rwa [Nat.add_sub_cancel])
    split
    · omega
    have t : i+1=100+6461 := by omega
    rw [t,e] at q
    exact (hg _ (by omega)).1 _ (by omega)
  have h := hg i (by omega)
  simp only [if_neg low,if_neg (by omega : ¬i+1<6561)]
  exact ⟨fun x hx => h.1 x (by omega),h.2.1,fun x hx _ => h.2.2 _ hx⟩

theorem capLate (k : Nat) (hk : 5 ≤ k) :
    ∃ H U J, AlignedLate H U J ∧ 8*k+8 ≤ H ∧ 2*U ≤ 9^k ∧
      18*((8*k+9)*J) ≤ (if k=5 then 2*9^k else 9^k) ∧ J < 9^k := by
  by_cases t : k≤8
  · obtain ⟨f,_,hf⟩ := late100
    have h : AlignedLate 80 843 100 := ⟨f,hf⟩
    have := powMono hk
    refine ⟨_,_,_,h,by omega,by omega,?_,by omega⟩
    split
    · omega
    have := powMono (by omega : 6 ≤ k)
    omega
  rw [if_neg (by omega : k ≠ 5)]
  by_cases m : k ≤ 23
  · have p := powMono (by omega : 9 ≤ k)
    exact ⟨_,_,_,weaken late192,by omega,by omega,by omega,by omega⟩
  obtain ⟨a,h,c⟩ := exponent (8*k+8) (by omega)
  let p := a+1
  have hp : 3 ≤ p := by
    by_cases hx : p ≤ 2
    · have r := powMono hx
      unfold p at *
      omega
    omega
  have d : 7*p+3 ≤ k := by
    unfold p
    by_cases hx : a ≤ 2
    · omega
    by_cases e : a=3
    · subst a;omega
    have := lin40 a (by omega)
    omega
  have v := powMono (by omega : 3*p+1 ≤ k)
  have u := powMono (by omega : (p+2)+(6*p+1) ≤ k)
  rw [Nat.pow_succ] at v
  rw [Nat.pow_add] at u
  have r : 18*(8*k+9) ≤ 9^(p+2) := by
    rw [Nat.pow_add]
    change 8*k+8 < 9^p at c
    omega
  have l := Nat.mul_le_mul_right (9^(6*p+1)) r
  rw [Nat.mul_assoc] at l
  have w := powMono (by omega : 6*p+1+1 ≤ k)
  rw [Nat.pow_succ] at w
  have := grows (6*p+1)
  exact ⟨_,_,_,weaken (latePower p hp),Nat.le_of_lt c,by omega,by omega,by omega⟩

end Nonary
