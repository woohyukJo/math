import Quaternary.Stride.Special
import Quaternary.Stride.Power
import Quaternary.Cap
namespace Quaternary.Stride

theorem capLate (k : Nat) (hk : 6 ≤ k) :
    ∃ H U J, Late H U J ∧ 3*k+3 ≤ H ∧ 2*U ≤ 4^k ∧
      8*((3*k+4)*J) ≤ 3*4^k ∧ J < 4^k := by
  by_cases b : k=6
  · subst k
    exact ⟨_,_,_,late24,by decide,by decide,by decide,by decide⟩
  by_cases s : k ≤ 12
  · have p := powMono (a:=7) (b:=k) (by omega)
    refine ⟨_,_,_,lateCycle (p:=4) (by decide) cycle40,by omega,by omega,?_,?_⟩
    · change 8*((3*k+4)*128)≤_;omega
    change 128<_;omega
  by_cases m : k ≤ 30
  · have p := powMono (a:=13) (b:=k) (by omega)
    refine ⟨_,_,_,lateCycle (p:=6) (by decide) cycle96.1,by omega,by omega,?_,?_⟩
    · change 8*((3*k+4)*2048)≤_;omega
    change 2048<_;omega
  by_cases e : k=31
  · subst k
    exact ⟨_,_,_,latePower 4 (by decide),by decide,by decide,by decide,by decide⟩
  obtain ⟨a,h,c⟩ := exponent (3*k+3) (by omega)
  let p := a+1
  have hp : 4 ≤ p := by
    by_cases hx : p ≤ 3
    · have := powMono hx;unfold p at *;omega
    omega
  have d : 7*p+4 ≤ k := by
    unfold p
    by_cases hx : a ≤ 3
    · omega
    have := lin40 a (by omega)
    omega
  have v := powMono (a:=3*p+1) (b:=k) (by omega)
  have u := powMono (a:=(p+1)+(6*p+3)) (b:=k) (by omega)
  rw [Nat.pow_succ] at v
  rw [Nat.pow_add,Nat.pow_succ _ p] at u
  change 3*k+3 < 4^p at c
  have l := Nat.mul_le_mul_right (4^(6*p+3)) (by omega : 3*k+4 ≤ 4^p)
  have w := powMono (a:=6*p+3) (b:=k) (by omega)
  have := grows (6*p+3)
  have z := Nat.mul_le_mul_left (3*k+4) (Nat.le_of_eq (twice (by omega : 1≤6*p+3)))
  rw [Nat.mul_left_comm] at z
  rw [Nat.mul_right_comm (4^p)] at u
  exact ⟨_,_,_,latePower p hp,Nat.le_of_lt c,by omega,by omega,by have := twice (by omega : 1≤6*p+3);omega⟩

structure Lag (k : Nat) (y : Nat → Int) : Prop where
  below : ∀ i, i<L k → y i < ((2*i+1 : Nat):Int)
  inside : ∀ i, i<L k → 0≤y i → y (i+1)+rho i=(F (y i).toNat : Int)+1
  enter : ∀ i, i<L k → y i<0 → y (i+1)+rho i≤3*(k:Int)-1

theorem lag6 {y : Nat → Int} (h : Lag 6 y) : y (L 6) ≤ 21 := by
  obtain ⟨f,inj,_,stop,step⟩ := cover14
  have good (i : Nat) (hi : i≤2048) : f i (y i).toNat := by
    induction i with
    | zero =>
      have := h.below 0 (by decide)
      exact inj _ (by omega) (by omega) _ (by omega)
    | succ i ih =>
      have e : i<L 6 := hi
      by_cases b : y i<0
      · have := h.enter i e b
        exact inj _ (by omega) (by omega) _ (by omega)
      have l := h.below i e
      have := h.inside i e (by omega)
      rw [show (y (i+1)).toNat=F (y i).toNat+1-(rho i+0) by omega]
      exact step _ (by omega) (by omega) _ (ih (by omega)) (by simp [eligible];omega)
  have := stop _ (good 2048 (by omega))
  change y 2048 ≤ 21
  omega

theorem Lag.upper {k : Nat} {y : Nat → Int} (h : Lag k y) (i : Nat) (hi : i<L k) :
    y (i+1)+rho i ≤ max (3*(k:Int)-1) ((F (y i).toNat : Int)+1) := by
  by_cases p : 0 ≤ y i
  · have := h.inside i hi p
    omega
  have := h.enter i hi (by omega)
  omega

theorem subLag {k : Nat} (hk : 6 ≤ k) {y : Nat → Int} (h : Lag (k+1) y) :
    Lag k (fun i => y (L k+i)-(4^k:Nat)) := by
  have hn := twice (by omega : 1≤k+1)
  rw [Nat.pow_succ] at hn
  have ht := twice (by omega : 1≤k)
  have hbig := powMono hk
  have b (i : Nat) (hi : i<L k) : rho (L k+i)=1+rho i := by
    simpa [small 1 (by decide)] using splitRho (by omega : 1≤k) hi 1
  constructor
  · intro i hi
    have := h.below (L k+i) (by omega)
    omega
  · intro i hi l
    have a := h.below (L k+i) (by omega)
    have t := h.inside (L k+i) (by omega) (by omega)
    let z := (y (L k+i)-(4^k:Nat)).toNat
    have c := s_prefix 1 k z (by unfold z;omega)
    rw [Nat.one_mul,small 1 (by decide),show 4^k+z=(y (L k+i)).toNat by unfold z;omega] at c
    have := b i hi
    rw [← Nat.add_assoc]
    unfold F at *
    unfold z at *
    omega
  · intro i hi l
    have t := h.upper (L k+i) (by omega)
    have d := s_le_of_lt_pow k (y (L k+i)).toNat (by omega)
    have := b i hi
    rw [← Nat.add_assoc]
    unfold F at t
    omega

end Quaternary.Stride
