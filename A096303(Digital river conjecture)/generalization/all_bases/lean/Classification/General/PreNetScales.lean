import Classification.General.PreNetScale
import Classification.General.Layout

/-! Construction of the child scale. With b^(5j) ≤ s < b^(5j+5), a width of 10(j+1) digits suffices. -/
namespace Classification.General.PreNearby.Spread

variable {b B n m e D i j k H L M N R x y w u t l : Nat} {f g : Nat → Int}
  {X Y : Nat → Nat → Int}

namespace Model
variable (P : Model b n)

theorem bracket {G N h : Nat} (hg : 2 ≤ G) (hh : G^N ≤ h) :
    ∃ ℓ : Nat, N ≤ ℓ ∧ G^ℓ ≤ h ∧ h < G^(ℓ+1) := by
  suffices ∀ k : Nat, h < G^k → ∃ ℓ : Nat, N ≤ ℓ ∧ G^ℓ ≤ h ∧ h < G^(ℓ+1) from
    this h (pow_grows hg h)
  intro k
  induction k with
  | zero =>
    have := Nat.pow_pos (n := N) (by omega : 0 < G)
    rw [Nat.pow_zero]
    omega
  | succ k ih =>
    intro hk
    by_cases h : h < G^k
    · exact ih h
    refine ⟨k, ?_, by omega, hk⟩
    by_cases hn : N ≤ k
    · exact hn
    have := Nat.pow_le_pow_right (by omega : 0 < G) (by omega : k+1 ≤ N)
    omega

private theorem line (hb : 2≤b) (a d : Nat) :
    ∃ J, ∀ j ≥ J, a*(10*(j+1))+d < b^j := by
  obtain ⟨J,p⟩ := affine_pow hb (a*10) (a*10+d)
  refine ⟨J,fun j h => ?_⟩
  rw [← Nat.mul_assoc,Nat.mul_succ,Nat.add_assoc]
  exact p j h

theorem scales (hb : 2≤b) (n k N : Nat) :
    ∃ S, ∀ s>S, ∃ w, N<w ∧ Scale b n k s w := by
  let C := coeff b n
  let U := unit b n*unit b n+2
  obtain ⟨A,hA⟩ := line hb 2 (n+2+1)
  obtain ⟨L,hL⟩ := line hb (4*k*C) 0
  obtain ⟨F,hF⟩ := line hb (8*k*(n+1)*4) 0
  obtain ⟨G,hG⟩ := line hb (4*8*k) 0
  obtain ⟨H,hH⟩ := line hb (4*C*U) (2*U)
  have big : 2≤b^5 := Nat.le_trans hb (by
    simpa using Nat.pow_le_pow_right (by omega : 0<b) (by decide : 1≤5))
  refine ⟨(b^5)^(A+L+F+G+H+N),?_⟩
  intro s high
  obtain ⟨j,large,lo,hi⟩ := bracket big (Nat.le_of_lt high)
  rw [← Nat.pow_mul,Nat.mul_comm 5,Nat.pow_mul] at lo
  rw [← Nat.pow_mul] at hi
  let w := 10*(j+1)
  have low : b^j ≤ (b^j)^5 := by
    simpa using Nat.pow_le_pow_right (Nat.pow_pos (n:=j) (by omega : 0<b)) (by decide : 1≤5)
  have high' := Nat.pow_le_pow_right (by omega : 0<b) (show j≤w by unfold w;omega)
  have extra : 2*w+(n+2+1)<b^j := hA j (by omega)
  refine ⟨w,by unfold w;omega,by unfold w;omega,by omega,?_,?_,?_⟩
  · have small : 4*(k*w)*C ≤ b^j := by
      rw [show 4*(k*w)*C=4*k*C*w by ac_rfl];exact Nat.le_of_lt (hL j (by omega))
    rw [← Nat.mul_assoc]
    have lim := Nat.mul_le_mul small (Nat.le_of_lt hi)
    rw [← Nat.pow_add] at lim
    exact Nat.le_trans lim (Nat.pow_le_pow_right (by omega) (by unfold w;omega))
  · rw [show 8*(k*w)*(n+1)*4=8*k*(n+1)*4*w by ac_rfl]
    exact Nat.le_trans (Nat.le_of_lt (hF j (by omega))) high'
  have small : need b n k w ≤ b^j*b^j := by
    have f : 4*(8*(k*w))<b^j := by
      rw [show 4*(8*(k*w))=4*8*k*w by ac_rfl];exact hG j (by omega)
    have d : (2*(2*(coeff b n*w))+2)*U < b^j := by
      rw [Nat.add_mul,show 2*(2*(coeff b n*w))*U=4*C*U*w by
        unfold C;rw [← Nat.mul_assoc 2 2];change 4*(coeff b n*w)*U=_;ac_rfl]
      exact hH j (by omega)
    unfold need
    rw [Nat.mul_assoc (4*(8*(k*w)))]
    have z := Nat.mul_le_mul f d
    rw [Nat.succ_mul,Nat.mul_succ] at z
    change _*((_+2)*U)+1 ≤ _
    omega
  apply Nat.le_trans (Nat.mul_le_mul (show n+2+1≤b^j by omega) (Nat.mul_le_mul small small))
  rw [show b^j*(b^j*b^j*(b^j*b^j))=(b^j)^5 by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul];ac_rfl]
  exact lo
end Model

end Classification.General.PreNearby.Spread
