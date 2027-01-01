import Classification.General.PreNearbyCube

/-!
Finite absorption estimate. The slack of one in the one-step sum
pays one unit of a reserve B*L at each level. After B*L levels the
failure fraction is at most energy(z)/L. No limiting argument is
taken in this estimate.
-/
namespace Classification.General.PreNearby

def Bank (b B L : Nat) :=
  ∀ g : Nat, b-1 ∣ g → 0 < g → g < L →
    total (trial b L B g) B + 1 ≤ (B:Int)*energy (g:Int)

variable {b B e L n : Nat} {z : Int}

theorem bank (hb : 2 ≤ b) (depth : Deep b L e) : Bank b (b^e) L :=
  fun _ dv pos tiny => step_energy hb depth dv pos tiny

theorem natural (z : Int) : energy (z.natAbs:Int)=energy z := by
  unfold energy
  split <;> split <;> omega

theorem upper (b B n : Nat) (z : Int) : cube B n (failed b B z) ≤ (↑(B^n : Nat):Int) := by
  have h := cube.mono (n:=n) (B:=B) (f:=failed b B z) (g:=fun _ => 1)
    (fun xs => by have := failed.range b B z xs; change _ ≤ (1:Int); omega)
  rwa [cube.const,Int.mul_one] at h

theorem remaining (hb : 2 ≤ b) (hp : 0 < B) (fund : Bank b B L) (span : n ≤ B*L)
    (dv : b-1 ∣ z.natAbs) :
    (↑(B*L : Nat):Int)*cube B n (failed b B z) ≤
      ↑(B^n : Nat)*((B:Int)*energy z+↑(B*L-n : Nat)) := by
  induction n generalizing z with
  | zero =>
    rw [cube,failed,Nat.pow_zero,Int.ofNat_one,Int.one_mul,Nat.sub_zero]
    have nonneg : 0 ≤ energy z := by unfold energy; split <;> omega
    have := Int.mul_nonneg (Int.ofNat_nonneg B) nonneg
    split <;> omega
  | succ n ih =>
    have pos : 0 < (B:Int) := Int.ofNat_lt.mpr hp
    have high := Int.ofNat_nonneg (B^(n+1))
    by_cases dead : z=0
    · subst z
      have zero : failed b B 0 = fun _ => 0 := funext (failed.zero b hp)
      rw [zero,cube.const,Int.mul_zero,Int.mul_zero]
      exact Int.mul_nonneg high (by simp [energy])
    by_cases outside : L ≤ z.natAbs
    · have big : (↑(B*L : Nat):Int) ≤ (B:Int)*energy z+↑(B*L-(n+1) : Nat) := by
        rw [energy,if_neg dead,Int.ofNat_mul]
        have := Int.mul_le_mul_of_nonneg_left (by omega : (L:Int) ≤ ↑z.natAbs+6)
          (Int.le_of_lt pos)
        omega
      apply Int.le_trans (Int.mul_le_mul_of_nonneg_left (upper b B (n+1) z) (Int.ofNat_nonneg _))
      rw [Int.mul_comm]
      exact Int.mul_le_mul_of_nonneg_left big high
    have win := fund _ dv (by omega) (by omega)
    rw [natural] at win
    let C : Int := ↑(B*L-n : Nat)
    let W : Int := ↑(B^n : Nat)
    have hW : 0 ≤ W := Int.ofNat_nonneg _
    have point (i : Nat) :
        (↑(B*L : Nat):Int)*cost b B n z i ≤
          W*((B:Int)*trial b L B z.natAbs i+C) := by
      rw [cost,trial]
      split
      · rw [← turn.energy_eq b z]
        exact ih (by omega) (turn.dvd hb dv i)
      rw [Int.mul_comm,Int.ofNat_mul]
      exact Int.mul_le_mul_of_nonneg_left (by unfold C;omega) hW
    have pay := total.mono (n:=B) (fun i _ => point i)
    rw [total.mul,total.mul,total.add,total.mul,total.const] at pay
    have balance : (↑(B*L-(n+1) : Nat):Int)+1=C := by unfold C; omega
    rw [failed.sum]
    apply Int.le_trans pay
    rw [Nat.pow_succ,Int.ofNat_mul,Int.mul_assoc]
    apply Int.mul_le_mul_of_nonneg_left _ hW
    rw [← Int.mul_add]
    apply Int.mul_le_mul_of_nonneg_left _ (Int.le_of_lt pos)
    omega

theorem absorption (hb : 2 ≤ b) (hp : 0 < B) (fund : Bank b B L)
    (dv : b-1 ∣ z.natAbs) :
    (L:Int)*cube B (B*L) (failed b B z) ≤ ↑(B^(B*L) : Nat)*energy z := by
  have bound := remaining hb hp fund (Nat.le_refl _) dv
  rw [Nat.sub_self, Int.ofNat_zero,Int.add_zero,Int.ofNat_mul,Int.mul_assoc,
    Int.mul_left_comm (↑(B^(B*L) : Nat):Int) (B:Int)] at bound
  exact Int.le_of_mul_le_mul_left bound (Int.ofNat_lt.mpr hp)

end Classification.General.PreNearby
