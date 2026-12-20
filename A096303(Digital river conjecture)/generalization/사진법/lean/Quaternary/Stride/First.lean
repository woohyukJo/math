import Quaternary.Stride.Checkpoint
import Quaternary.Stride.Sharp
namespace Quaternary.Stride

structure Track (k M : Nat) (v : Nat → Int) : Prop where
  diag : Diag v 0 M
  phase : ∀ i, 2*i < M → 0≤v i → Fast i (v i).toNat
  above : ∀ i, 2*i < M → v i < 0 → v (i+1) ≤ 12*(k:Int)
  reset : ∀ i, 2*i < M → (M:Int) ≤ v i → v (i+1) ≤ 12*(k:Int)

theorem afterExit {k M H U J B : Nat} {v : Nat → Int} (h : Track k M v)
    (sze : Size k H U J) (eq : 2*B=M) (i : Nat) (hi : J ≤ i) (hb : i < B) (hv : (M:Int) ≤ v i) :
    v B ≤ U := by
  obtain ⟨_,f,hf⟩ := sze.late
  have flo := sze.floor
  have prop (j : Nat) (hj : i+1 ≤ j) (hu : j ≤ B) : f j (v j).toNat := by
    induction hj with
    | refl =>
      have := h.reset i (by omega) hv
      exact (hf (i+1) (by omega)).1 _ (by omega)
    | @step j hj ih =>
      change i+1 ≤ j at hj
      have b := ih (by omega)
      have c := hf (j+1) (by omega)
      change f (j+1) (v (j+1)).toNat
      by_cases n : v j < 0
      · have := h.above j (by omega) n
        exact c.1 _ (by omega)
      by_cases a : (M:Int) ≤ v j
      · have := h.reset j (by omega) a
        exact c.1 _ (by omega)
      have d := h.diag j (by omega) (by omega) (by omega) (by omega)
      rw [show (v (j+1)).toNat=F (v j).toNat+1-(rho j+0) by omega]
      exact (hf j (by omega)).2.2.1 _ b trivial
  have := (hf B (by omega)).2.1 _ (prop B (by omega) (by omega))
  omega

theorem firstExit {k M : Nat} {v : Nat → Int} (hk : 250 ≤ k) (hm : M=4^k)
    (h : Track k M v) (last : v (L k) < M) : 32*v (L k) ≤ 29*(M:Int) := by
  obtain ⟨H,U,J,sze⟩ := sizes k hk
  cases k with
  | zero => omega
  | succ k =>
    have u := twice (by omega : 1≤k+1)
    have t := twice (by omega : 1≤k)
    by_cases l : ∃ i, 3*L k ≤ i ∧ i < L (k+1) ∧ (M:Int) ≤ v i
    · obtain ⟨i,a,b,c⟩ := l
      have d := sze.delay
      have s := sze.small
      simp only [Nat.add_sub_cancel] at d s
      have := Nat.mul_le_mul_right (J+302) (by omega : 1 ≤ 128*(3*(k+1)+4))
      have := afterExit h sze (by omega : 2*L (k+1)=M) i (by omega) b c
      rw [Nat.pow_succ] at hm
      change 32*v (L (k+1))≤_
      omega
    apply lagEnd (by omega) hm h.diag _ h.phase
    · intro i a b
      by_cases e : (M:Int) ≤ v i
      · by_cases g : i=L (k+1)
        · subst i; exact last
        exact (l ⟨i,a,by omega,e⟩).elim
      omega
    intro i hi n
    have := h.above i hi n
    omega

theorem phase {k P d M i : Nat} {y : Int} (hp : P=4^k)
    (hd : d%2=0) (hm : M+8*P=2*d ∨ M+5*P=2*d)
    (hi : i≤d) (he : Chi (d-i) y) (l : 0≤(M:Int)-1-y) :
    Fast i ((M:Int)-1-y).toNat := by
  have := digitMod P
  have e : s P=1 := hp.symm ▸ powSum k
  unfold Fast Chi at *
  by_cases b : i%2=0
  · rw [show (d-i)%2=0 by omega] at he
    rw [b]
    omega
  rw [show (d-i)%2=1 by omega] at he
  rw [show i%2=1 by omega]
  omega

end Quaternary.Stride
