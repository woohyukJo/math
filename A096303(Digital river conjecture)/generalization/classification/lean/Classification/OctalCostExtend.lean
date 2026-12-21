import Classification.OctalCostTile
namespace Classification.Octal.Cost

variable {k a x y j t l : Nat} {f : Nat → Nat}

/-- For a jump crossing a boundary N, charge the path up to N-1
    at length at most N-x+2, also no longer than the actual jump. -/
theorem across (ha : a=1 ∨ a=2) (hk : 3≤k) (v : Valid a k f)
    (keep : Preserves a k f) (hj : j<8) (ht : t<8^k) (early : x<j*8^k)
    (le : j*8^k+t≤x+l)
    (pre : Pays (min l (j*8^k-x+2)) (price (k+1) (O.s x))
      (total a k f j-extend a k f x)) :
    Pays l (price (k+1) (O.s x))
      (extend a k f (j*8^k+t)-extend a k f x) := by
  have pos : 0<j := by
    by_cases h : j=0
    · rw [h,Nat.zero_mul] at early;omega
    omega
  rw [inside _ _ _ _ ht,trim,if_neg (by omega : j≠0)]
  by_cases active : E a k<f t
  · obtain ⟨time,g⟩ := lossSpec ha hk v keep ht active
    have scale := g.scale (R j)
    rw [Nat.mul_add] at scale
    have eq : R j*Z k*484=R j*Y k*625 := by
      rw [Nat.mul_assoc,reserveEq hk,← Nat.mul_assoc]
    have b := blend (pre.length (Nat.min_le_right _ _))
      (crossingPrice hk pos hj early (by omega : 1≤j*8^k-x)) eq scale time
    exact (b.length (by omega : j*8^k-x+t≤l)).weaken (by omega) (Nat.le_refl _)
  rw [Nat.sub_eq_zero_of_le (by omega : f t≤E a k),Nat.mul_zero,Nat.add_zero]
  exact pre.length (Nat.min_le_left _ _)

theorem extensionStep (ha : a=1 ∨ a=2) (hk : 3≤k) (v : Valid a k f)
    (keep : Preserves a k f) (lt : x<y) (lim : y<8^(k+1))
    (le : y≤x+l) (ok : jump a l=true) :
    Pays l (price (k+1) (O.s x)) (extend a k f y-extend a k f x) := by
  induction y using Nat.strongRecOn generalizing l with
  | ind y ih =>
    obtain ⟨j,t,hj,ht,rfl⟩ := pieces k y lim
    by_cases cross : x<j*8^k
    · apply across ha hk v keep hj ht cross le
      have pos : 0<j := by
        by_cases h : j=0
        · rw [h,Nat.zero_mul] at cross;omega
        omega
      rw [← copyEnd a k j f pos]
      by_cases hit : x=j*8^k-1
      · rw [← hit,Nat.sub_self]
        unfold Pays;rw [Nat.zero_mul];omega
      obtain ⟨u,hu,ub,g⟩ := nearJump a (j*8^k-1-x)
      by_cases h : l≤u
      · exact (ih _ (by omega : j*8^k-1<j*8^k+t) (by omega) (by omega)
          (by omega : j*8^k-1≤x+l) ok).length (by omega)
      exact (ih _ (by omega : j*8^k-1<j*8^k+t) (by omega) (by omega)
        (by omega : j*8^k-1≤x+u) g).length (by omega)
    let r := x-j*8^k
    have small : r<t := by unfold r;omega
    have same : x=j*8^k+r := by unfold r;omega
    rw [same]
    exact samePiece v hj small ht (by omega) ok

theorem extended (ha : a=1 ∨ a=2) (hk : 3≤k) (v : Valid a k f)
    (keep : Preserves a k f) : Valid a (k+1) (extend a k f) := by
  refine ⟨?_,fun le lim => increasing v le lim,
    fun lt lim reach step => extensionStep ha hk v keep lt lim reach step⟩
  rw [copyZero _ _ _ (O.pow_pos k),v.zero,Nat.mul_zero]

end Classification.Octal.Cost
