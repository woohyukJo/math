import Quaternary.Stride.Two
namespace Quaternary.Stride

theorem tailBlock {k K e M P T X V q : Nat}
    (cy : Cycle X V (L k)) (hb : 8*k+8≤X) (hv : V+1<P)
    (hk : 250 ≤ k) (hp : P=4^k) (hm : M=3*P)
    (ht : 5*P < T) (hq : q=4 ∨ q=3)
    {y : Nat → Int} (tr : Trace K e T y)
    (near : (M:Int)-1-y ((q+1)*L k) ≤ X) :
    (M:Int)-1-y (q*L k) ≤ X ∧
    ∀ j≤L k, (M:Int)-1-y ((q+1)*L k-j) ≤ V := by
  have hs : s q≤3 := by
    rcases hq with rfl|rfl
    · rw [show s 4=1 from powSum 1];omega
    rw [small 3 (by decide)];omega
  obtain ⟨f,inj,peak,stop,step⟩ := cy (3-s q)
  let N := (q+1)*L k
  let w := fun j => ((M:Int)-1-y (N-j)).toNat
  have t := twice (by omega : 1≤k)
  have n : N ≤ 5*P := by unfold N;rcases hq with rfl|rfl <;> omega
  have b (j : Nat) (hj : j ≤ L k) : f j (w j) := by
    induction j with
    | zero => exact inj 0 (by omega) (by omega) _ (by unfold w N;rw [Nat.sub_zero];omega)
    | succ j ih =>
      let i := N-(j+1)
      have hi : i+1=N-j := by unfold i N;rw [Nat.succ_mul];omega
      have a := ih (by omega)
      have d := step j (by omega) (by omega) _ a rfl
      have z := peak j (by omega) (by omega) _ a
      have c : rho i + rho j = s q+3*k-1 := by
        have l := comp (by omega : 1≤k) (i:=j) (by omega)
        have u := splitRho (by omega : 1≤k) (i:=L k-1-j) (by omega) q
        rw [show q*L k+(L k-1-j)=i by unfold i N;rw [Nat.succ_mul];omega] at u
        omega
      have g := tr i (by omega)
      rw [hi] at g
      unfold w at z d
      change f (j+1) ((M:Int)-1-y i).toNat
      rw [g]
      unfold update
      rw [if_pos (by omega : 0 ≤ y (N-j))]
      by_cases l : (y (N-j)).toNat < M
      · have e' := (doubleBlock k ((M:Int)-1-y (N-j)).toNat (by omega)).1
        rw [show 3*4^k-1-((M:Int)-1-y (N-j)).toNat=(y (N-j)).toNat by omega] at e'
        rw [show ((M:Int)-1-(y (N-j)+s (y (N-j)).toNat-rho i)).toNat =
          F ((M:Int)-1-y (N-j)).toNat+0-(rho j+(3-s q)) by unfold F;omega]
        exact d
      exact inj _ (by omega) (by omega) _ (by omega)
  constructor
  · rw [Nat.zero_add] at stop
    have := stop _ (b (L k) (by omega))
    unfold w N at this
    rw [Nat.succ_mul,Nat.add_sub_cancel] at this
    omega
  intro j hj
  have := peak _ (by omega) (by omega) _ (b j hj)
  unfold w N at this
  omega

theorem tail {k K e M P T H X J : Nat} (sze : Size k H X J) (hk : 250 ≤ k) (hp : P=4^k)
    (hm : M=3*P) (ht : 5*P < T) {y : Nat → Int} (tr : Trace K e T y)
    (near : (M:Int)-1-y (5*L k) ≤ X)
    (t : Nat) (hl : 3*L k≤t) (hu : t≤4*L k) : -((W (3*k-1)):Int) ≤ y t-M := by
  obtain ⟨p,rfl,ep,lp,le⟩ := sze.period
  have cy := (closeCycle (j:=k) (forward p lp) (by omega) (by omega)).1
  have f := sze.floor
  have g := sze.small
  have h := powMono (a:=k-1) (b:=k) (by omega)
  have l := powStrict (a:=3*p) (b:=2*(3*k-1)/27) (by omega)
  have r := powStrict (a:=3*p+1) (b:=k) (by omega)
  rw [Nat.pow_succ] at r
  have := grows (3*p)
  have top : 4^(3*p)+1<P := by omega
  have hb : 8*k+8≤4^p := by obtain ⟨_,_,hb,_⟩ := sze.tail;exact hb
  have a := tailBlock cy hb top hk hp hm ht (Or.inl rfl) tr near
  have b := tailBlock cy hb top hk hp hm ht (Or.inr rfl) tr a.1
  have z := b.2 (4*L k-t) (by omega)
  rw [show (3+1)*L k-(4*L k-t)=t by omega] at z
  unfold W
  omega

end Quaternary.Stride
