import Quaternary.Forward
import Quaternary.GuardCheck
import Quaternary.Stride.Special
namespace Quaternary.Stride
open Base

structure Guard (k : Nat) (f : Nat → Nat) : Prop where
  width : ∀ j, 2*j < 3*k → f j ≤ 4^k
  inject : ∀ j, 2*j < 3*k → 3*k ≤ f j + 3 + rho j
  step : ∀ j, 2*(j+1) < 3*k → ∀ x < f (j+1), F x ≤ f j + 1 + rho j
  after : ∀ x < f 0, x%3=0 →
    2≤k ∧ (k=2 → F x+4≤3*k) ∧ (3*k ≤ F x →
      F x-3*k < 4^k ∧ F (F x-3*k)+3≤3*k ∧ (6≤k ∨ F (F x-3*k)+8≤3*k))

def hint (mask j : Nat) := (mask >>> (13*j))%8192

def goodStep (a b m j : Nat) :=
  decide (hint m j ≤ 6*a) &&
  decide (3+hint m j + ds (2*j) ≥ 3*b) &&
  (decide (2*(j+1) ≥ 3*b) || decide (upper (hint m (j+1)-1) ≤ hint m j+1+ds (2*j)))

theorem fromHint (a b m u : Nat)
    (ok : allN (goodStep a b m) ((3*b+1)/2) = true)
    (w : 6*a ≤ 4^a ∨ (a=1 ∧ b=1 ∧ m=0))
    (t : 3≤a ∨ (a=2 ∧ b=2 ∧ hint m 0≤3) ∨ (a=1 ∧ hint m 0=0))
    (h1 : upper (hint m 0-1)+1 ≤ 3*a+u)
    (h2 : 0 < u → u ≤ 6*a ∧ upper (u-1)+3 ≤ 3*a ∧ (6≤a ∨ upper (u-1)+8 ≤ 3*a))
    (hu : u < 65536)
    (k : Nat) (lo : a ≤ k) (hi : k ≤ b) : ∃ f, Guard k f := by
  have pow := powMono lo
  have g (j : Nat) (hj : 2*j < 3*b) := allN_spec ok j (by omega)
  simp only [goodStep,Bool.and_eq_true,Bool.or_eq_true,ds_eq,decide_eq_true_eq] at g
  have sm (j : Nat) : hint m j < 8192 := Nat.mod_lt _ (by decide)
  refine ⟨hint m,?_,?_,?_,?_⟩
  · intro j hj
    have := g j (by omega)
    rcases w with h|⟨_,_,rfl⟩
    · omega
    simp [hint]
  · intro j hj
    have := g j (by omega)
    unfold rho;omega
  · intro j hj x hx
    have := g j (by omega)
    have := sm (j+1)
    have r := upperSpec (y := hint m (j+1)-1) (x := x) (by omega) (by omega)
    unfold rho;omega
  intro x hx he
  rcases t with t|⟨rfl,rfl,h⟩|t
  · have := sm 0
    have r := upperSpec (x := x) (y := hint m 0-1) (by omega) (by omega)
    refine ⟨by omega,by omega,fun h => ?_⟩
    have := h2 (by omega)
    have p := upperSpec (x := F x-3*k) (y := u-1) (by omega) (by omega)
    omega
  · rw [show x=0 by omega,show F 0=0 by simp [F,s_zero]]
    omega
  omega

theorem smallRev (a : Nat) (ha : 5≤a) :
    ∃ Q, 2*(Q+1)≤4^a ∧ Comparison 1 (3*(a+2)) Q := by
  by_cases h : a≤19
  · have := powMono ha
    exact ⟨220,by omega,revMono rev64 (by decide) (by omega) (by decide)⟩
  by_cases u : a≤254
  · have := powMono (a:=20) (b:=a) (by omega)
    exact ⟨1538,by omega,revMono rev1 (by decide) (by omega) (by decide)⟩
  by_cases m : 3*(a+2) ≤ 4^24
  · have := powMono (a:=25) (b:=a) (by omega)
    exact ⟨_,by omega,revMono revMedium (by decide) m (Nat.le_refl _)⟩
  let j := 3*(a+2)/6
  have e := powMono (a:=j+1) (b:=a) (by unfold j;omega)
  rw [Nat.pow_succ] at e
  have := grows j
  exact ⟨4^j,by omega,revMono (bigRev _ (by omega : 4^24≤3*(a+2))) (by decide)
    (Nat.le_refl _) (Nat.le_refl _)⟩

theorem largeGuard (k : Nat) (hk : 1024≤k) : ∃ f, Guard k f := by
  obtain ⟨a,l,r⟩ := exponent k (by omega)
  rw [Nat.pow_succ] at r
  have ha : 5≤a := by
    by_cases h : a≤4
    · have := powMono h;omega
    omega
  obtain ⟨Q,b,g,hg⟩ := smallRev a ha
  have : ∃ d, 3*k≤d*4^a ∧ 2*(d*4^a)≤9*k ∧ d≤12 ∧ s d≤3 := by
    by_cases h : 3*k≤4*4^a
    · exact ⟨4,h,by omega,by decide,by rw [← ds_eq];decide +kernel⟩
    by_cases m : 3*k≤6*4^a
    · exact ⟨6,m,by omega,by decide,by rw [← ds_eq];decide +kernel⟩
    by_cases n : 3*k≤9*4^a
    · exact ⟨9,n,by omega,by decide,by rw [← ds_eq];decide +kernel⟩
    exact ⟨12,by omega,by omega,by decide,by rw [← ds_eq];decide +kernel⟩
  obtain ⟨d,dl,du,hd,sd⟩ := this
  have width (i : Nat) : d*4^a+g i+1 ≤ 5*k := by have := (hg i).2.1;omega
  have h := linear k (by omega)
  have e : 6*k<4^(a+3) := by rw [Nat.pow_add];omega
  refine ⟨fun i => d*4^a+g i+1,fun j _ => Nat.le_trans (width j) (by omega),
    fun j _ => by omega,?_,?_⟩
  · intro j _ x hx
    have := width (j+1)
    by_cases m : x<d*4^a
    · have hx' : d*4^a≤12*4^a := Nat.mul_le_mul_right _ hd
      have := s_le_of_lt_pow (a+2) x (by rw [Nat.pow_add];omega)
      have := (hg j).1
      unfold F;omega
    have := (hg (j+1)).2.1
    have c := s_prefix d a (x-d*4^a) (by omega)
    rw [Nat.add_sub_of_le (by omega)] at c
    have z := (hg j).2.2 (x-d*4^a) (by omega)
    unfold F at *
    omega
  intro x hx _
  have := width 0
  have := lin40 a (by omega)
  have := s_le_of_lt_pow (a+3) x (by omega)
  have := s_le_of_lt_pow (a+3) (F x-3*k) (by unfold F;omega)
  unfold F at *
  omega

end Quaternary.Stride
