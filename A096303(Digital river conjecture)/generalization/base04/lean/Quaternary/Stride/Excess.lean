import Quaternary.Stride.Size
import Quaternary.Stride.Initial
namespace Quaternary.Stride

structure Spec (k Q : Nat) : Prop where
  comparison : Comparison 3 (3*k+6) Q
  bound : Q ≤ W (3*k-1)
  small : Q < 4^k
  cases : Q ≤ 4*k ∨ (k=250 ∧ Q ≤ 4^22)

set_option exponentiation.threshold 250 in
theorem spec (r : Nat) : ∃ Q, Spec (scale r) Q := by
  cases r with
  | zero =>
    rw [scale]
    exact ⟨4^22,revMono rev3 (by decide) (by decide) (Nat.le_refl _),
      powMono (by decide),powStrict (by decide), Or.inr ⟨rfl,Nat.le_refl _⟩⟩
  | succ r =>
    rw [scale]
    obtain ⟨Q,hq,⟨f,hf⟩⟩ := expBound r
    let a := scale r
    let k := 4^a
    have hk : 250 ≤ k := by
      have := scaleLower (r+1)
      change 250+(r+1) ≤ k at this
      omega
    change 2*Q ≤ k at hq
    have w := lin40 (2*(3*k-1)/27) (by omega)
    have l := linear k (by omega)
    change ∃ T, Spec k T
    refine ⟨4*k,⟨fun i => 3*k+f i,?_⟩,by unfold W;omega,by omega,Or.inl (by omega)⟩
    intro i
    dsimp only
    have b := hf i
    have c := (hf (i+1)).2.1
    refine ⟨by omega,by omega,?_⟩
    intro x hx
    by_cases h : x < 3*k
    · have d := s_le_of_lt_pow (a+1) x (by rw [Nat.pow_succ]; unfold k at *; omega)
      unfold F a at *
      omega
    have d := s_prefix 3 a (x-3*k) (by change _ < k;omega)
    rw [show 3*4^a+(x-3*k)=x by change 3*k+(x-3*k)=x; omega,small 3 (by decide)] at d
    have e := b.2.2 (x-3*k) (by omega)
    unfold F at *
    omega

/-- Positive-side comparison across any clock position. -/
theorem posBound {k K i e P M : Nat} (hp : P=4^k) (hm : M=3*P)
    (hK : K ≤ M) {y : Int} {u : Nat} (hy : y < (M:Int)+P) (hu : 3*k+6 ≤ u)
    (cross : ∀ z, z < P → y = (M:Int)+z → F z+3 ≤ u+rho i) :
    update K e i y ≤ (M:Int)+u := by
  unfold update
  split
  · by_cases l : y.toNat < M
    · have d := s_le_of_lt_pow (k+1) y.toNat (by rw [Nat.pow_succ]; omega)
      omega
    let z := y.toNat-M
    have hz : z < P := by unfold z; omega
    have d := s_prefix 3 k z (by omega)
    rw [show 3*4^k+z=y.toNat by unfold z; omega,small 3 (by decide)] at d
    have t := cross z hz (by unfold z; omega)
    unfold F z at t
    unfold z at d
    omega
  · omega

def Trace (K e T : Nat) (y : Nat → Int) :=
  ∀ i < T, y i = update K e i (y (i+1))

def reduced (K : Nat) (y : Int) := -((K/2 : Nat) : Int) ≤ y ∧ y ≤ K

theorem controlTrace {k K e T Q : Nat} (hk : 250 ≤ k) (he : e ≤ 1)
    (lo : 3*4^k-2 ≤ K) (hi : K ≤ 3*4^k) (ht : T ≤ U K)
    (sp : Spec k Q) {y : Nat → Int} (tr : Trace K e T y) (init : reduced K (y T)) :
    ∀ i ≤ T, -((K/2 : Nat) : Int) ≤ y i ∧ y i ≤ (3*4^k : Nat) + (Q:Int) := by
  obtain ⟨f,hf⟩ := sp.comparison
  have ub := sp.small
  unfold reduced at init
  have h (n i : Nat) (e' : i+n=T) :
      -((K/2 : Nat) : Int) ≤ y i ∧ y i ≤ (3*4^k : Nat) + (f i:Int) := by
    induction n generalizing i with
    | zero => rw [Nat.add_zero] at e'; subst i; omega
    | succ n ih =>
      have prev := ih (i+1) (by omega)
      have a := hf i
      have b := hf (i+1)
      rw [tr i (by omega)]
      constructor
      · have := linear k (by omega)
        have t := rhoPow (K/6) i (by change i ≤ U K; omega) (by omega)
        have c := rhoPow (K/6) (i+e) (by change _ ≤ U K;omega) (by omega)
        have d := s_le_of_lt_pow (k+1) (-1-y (i+1)).toNat (by rw [Nat.pow_succ];omega)
        have := linear k (by omega)
        unfold update
        split <;> omega
      exact posBound rfl rfl hi (by omega) a.1 (fun z _ h => a.2.2 z (by omega))
  intro i hi'
  have := h (T-i) i (by omega)
  have := hf i
  omega

end Quaternary.Stride
