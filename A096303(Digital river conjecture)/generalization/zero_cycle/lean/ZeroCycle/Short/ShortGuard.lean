import ZeroCycle.Short.Words
namespace ZeroCycle.Short

def carryTick (d K i r : Nat) :=
  let j := K-1-i
  max (K-2) (upper d (d+1) (r-1) j) - ds (d+1) j

def carryLimit (d l u : Nat) :=
  min ((d-1)*(d*(l-u))) (if u=2 then (d+1)^2+2*d else (d+1)^u-1)

def carryTest (d l h u : Nat) :=
  let L := carryLimit d l u
  decide (L<(d+1)^4) && decide (scan (carryTick d (d*h)) L (d*h) 0 0 ≤ L)

def shortTests (d : Nat) :=
  carryTest d 4 4 2 && carryTest d 5 9 2 && carryTest d 10 17 3 &&
  carryTest d 18 26 4 && carryTest d 27 32 4 &&
  decide ((d+1)^3+2*(d+1)^2+2*d+1≤(d-1)*(d*28))

set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
theorem carryTests (d : Nat) (hd : 5≤d) (hu : d≤15) : shortTests d=true := by
  rcases (show d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨ d=14 ∨ d=15 by omega) with
    h|h|h|h|h|h|h|h|h|h|h <;> subst d <;> decide +kernel

namespace Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def Guard (k : Nat) :=
  ∃ (U u : Nat) (f : Nat → Nat), U+1≤b^k ∧ (∀ x<U, R.s x≤D*u) ∧
    U≤(D-1)*(D*(k-u)) ∧ u≤k ∧
    (∀ i<D*k, f i≤U ∧ D*k≤f i+2+R.s i) ∧
    ∀ i, i+1<D*k → ∀ x<f (i+1), R.EqD x i → R.F x≤f i+R.s i

theorem finiteGuard {l h u k : Nat} (lo : l≤k) (hi : k≤h) (hk : 4≤k) (hu : u≤4)
    (test : carryTest D l h u=true) (r : h≤32) : R.Guard k := by
  let U := carryLimit D l u
  simp only [carryTest,Bool.and_eq_true,decide_eq_true_eq] at test
  have p := R.pow_mono hk
  have d := R.low
  have a := R.base
  have g := R.Blarge
  have m := R.squareLarge
  have bnd := R.Llarge
  have fits : U<b^4 := by rw [a];exact test.1
  have e : U≤(D-1)*(D*(k-u)) := Nat.le_trans (Nat.min_le_left _ _)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  have lmt := Nat.mul_le_mul_left D r
  obtain ⟨w,s,_,cap,z⟩ := scan_ok test.2 (Nat.le_refl _) (Nat.zero_add _)
  let f := fun i => w (D*h-i)
  have len := Nat.mul_le_mul_left D hi
  have step (i : Nat) (lt : i<D*k) :
      f i=max (D*h-2) (upper D b (f (i+1)-1) i)-R.s i := by
    have t := z (D*h-(i+1)) (by omega) (by omega)
    dsimp only [carryTick] at t
    rw [show D*h-(i+1)+1=D*h-i by omega,show D*h-1-(D*h-(i+1))=i by omega,
      ← R.base,R.ds_eq _ (by omega)] at t
    exact t
  have bound (i : Nat) : f i≤U := cap _ (by omega) (by omega)
  refine ⟨U,u,f,by omega,?_,e,by omega,fun i lt => ⟨bound _,by have := step _ lt;omega⟩,?_⟩
  · intro x hx
    have h : x<(if u=2 then b^2+2*D else b^u-1) := by
      unfold U carryLimit at hx
      rw [← R.base] at hx
      omega
    by_cases t : u=2
    · rw [if_pos t] at h
      subst u
      by_cases sm : x<b^2
      · exact R.lowDigits _ _ sm
      have v := R.prefixSum 1 2 (x-b^2) (by change _<R.M;unfold M at *;omega)
      rw [Nat.one_mul,Nat.add_sub_of_le (by omega),R.small 1 R.nontriv] at v
      have j := R.s_div (x-b^2)
      have q := (Nat.div_lt_iff_lt_mul R.pos).mpr (by omega : x-b^2<2*b)
      rw [R.small ((x-b^2)/b) (by omega)] at j
      have := Nat.mod_lt (x-b^2) R.pos
      omega
    rw [if_neg t] at h
    exact R.lowDigits _ _ (by omega)
  intro i lt x hx ph
  have := bound (i+1)
  have := R.upper_ok ph (by omega : x≤f (i+1)-1) (by omega)
  have := step i (by omega)
  omega

theorem smallGuard {k : Nat} (hk : 4≤k) (le : k≤32) : R.Guard k := by
  have p := carryTests D R.low R.maxD
  simp only [shortTests,Bool.and_eq_true] at p
  obtain ⟨⟨⟨⟨⟨a,c⟩,e⟩,g⟩,h⟩,_⟩ := p
  by_cases z : k≤4
  · exact R.finiteGuard hk z hk (by decide) a (by decide)
  by_cases w : k≤9
  · exact R.finiteGuard (by omega) w hk (by decide) c (by decide)
  by_cases v : k≤17
  · exact R.finiteGuard (by omega) v hk (by decide) e (by decide)
  by_cases s : k≤26
  · exact R.finiteGuard (by omega) s hk (by decide) g (by decide)
  exact R.finiteGuard (by omega) le hk (by decide) h (by decide)
end Radix
end ZeroCycle.Short
