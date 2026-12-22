import Ternary.Tail
import Ternary.Special
import Ternary.Stages
namespace Ternary

theorem upperStep {K k : Nat} (hk : 1094 ≤ k) (hK : K ≤ 2*3^k)
    {f : Nat → Nat} (hf : ∀ i, 2*k+2 ≤ f i ∧ f i ≤ 3*k ∧
      ∀ x ≤ f (i+1), F x+1 ≤ f i+s i)
    (e i : Nat) (hi : 3^k ≤ i) (y : Int) (hy : y ≤ ((2*3^k+f ((i+1)%3^k) : Nat) : Int)) :
    update K e i y ≤ ((2*3^k+f (i%3^k) : Nat) : Int) := by
  have p := linear k (by omega)
  have a := hf (i%3^k)
  have b := hf ((i+1)%3^k)
  have c := cost_mod hi
  unfold update
  split
  · by_cases h : y.toNat < 2*3^k
    · have := s_le_of_lt_pow (k+1) y.toNat (by rw [Nat.pow_succ]; omega)
      omega
    let z := y.toNat-2*3^k
    have bz : z ≤ f ((i+1)%3^k) := by unfold z; omega
    have d := s_prefix 2 k z (by omega)
    rw [show 2*3^k+z=y.toNat by unfold z; omega,small 2 (by decide)] at d
    by_cases last : i%3^k+1 = 3^k
    · have t := s_compl k 0 (by omega)
      rw [Nat.sub_zero,s_zero,show 3^k-1=i%3^k by omega] at t
      have l := linear (k/4) (by omega)
      have u := s_le_of_lt_pow (k/4) z (by omega)
      unfold z at *
      omega
    have step : (i+1)%3^k=i%3^k+1 := by
      have := Nat.mod_lt i (by omega : 0 < 3^k)
      rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : i%3^k+1<3^k)]
    rw [step] at bz
    have t := a.2.2 z bz
    unfold F z at t
    unfold z at d
    omega
  · omega

theorem early {K k e : Nat} (hk : 1094 ≤ k) (hK : 2*3^k-1 ≤ K)
    (hK' : K ≤ 2*3^k) (he : e ≤ 1) (sp : Rev (2*k+2) (3*k)) :
    Segment K e (U K-W K) (5*3^k) (reduced K) (ready k) := by
  obtain ⟨f,hf⟩ := sp
  have p := linear k (by omega)
  have hw : 3^(k+2) ≤ W K := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_add] at hw
  have hu : 3^(K/10+1) ≤ U K := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at hu
  change W K * 3 ≤ U K at hu
  let a := 5*3^k
  have ha : a+1 ≤ U K-W K := by unfold a; omega
  have aux (n : Nat) (hn : a+n ≤ U K-W K) (hpos : 0 < n) (z : Int)
      (hl : -((K/2 : Nat) : Int) ≤ z) (hz : z ≤ ((2*3^k+f ((a+n)%3^k) : Nat) : Int)) :
      ready k (run K e a n z) := by
    induction n generalizing z with
    | zero => omega
    | succ n ih =>
      rw [← Nat.add_assoc] at hn hz
      have ub := upperStep hk hK' hf e (a+n) (by unfold a; omega) z hz
      have d := s_le_of_lt_pow k (-1-z).toNat (by omega)
      rw [run]
      by_cases h : n = 0
      · subst n
        rw [run]
        have q := (hf ((a+0)%3^k)).2.1
        have b := s_le_of_lt_pow (k+2) (a+0) (by rw [Nat.pow_add]; unfold a; omega)
        have c := s_le_of_lt_pow (k+2) (a+0+e) (by rw [Nat.pow_add]; unfold a; omega)
        unfold ready center
        refine ⟨?_,by omega⟩
        unfold update
        split <;> omega
      have b := s_le_of_lt_pow (K/4) (a+n) (by change a+n < U K; omega)
      have c := s_le_of_lt_pow (K/4) (a+n+e) (by change a+n+e < U K; omega)
      apply ih (by omega) (by omega) _ _ ub
      unfold update
      split <;> omega
  change Segment K e (U K-W K) a _ _
  refine ⟨by omega,?_⟩
  intro y hy
  unfold reduced at hy
  exact aux _ (by omega) (by omega) y hy.1 (by omega)

structure Remaining (K e k : Nat) : Prop where
  first : Segment K e (5*3^k) (3*3^k) (ready k) (middle k)
  second : Segment K e (3*3^k) (3^k) (middle k) (near k)

def Intervals := ∀ r,
  Remaining (2*scale (r+1)-1) 0 (scale r) ∧ Remaining (2*scale (r+1)) 1 (scale r)

theorem intervals (h : Intervals) : AllStages := by
  intro r
  have hk := scaleLower r
  obtain ⟨a,b⟩ := h r
  have eq : scale (r+1)=3^(scale r) := rfl
  exact ⟨⟨early (by omega) (by omega) (by omega) (by decide) (special r),a.first,a.second,
      tailBound (by omega) (by omega) (by omega) (by decide) (special r)⟩,
    ⟨early (by omega) (by omega) (by omega) (by decide) (special r),b.first,b.second,
      tailBound (by omega) (by omega) (by omega) (by decide) (special r)⟩⟩

end Ternary
