import DRCand
namespace Classification.Binary
open DR DR.Cand

/-- The row bounds have two uses. They keep all inputs in the same
    prefix block and put the last short segment in the domain of Pe. -/
theorem bounds {k h A B : Nat} (hk : 10≤k) (hh : h=2^k) (ha : A=2^h)
    (rev : RevBound 1 k B) (small : B≤2*k) (y : Int)
    (low : -(h:Int)-1≤y) (up : y≤(h:Int)+B) (j : Nat) (hj : j≤A) :
    let v := signedSeg h 1 (A-j) j y;
    -(A:Int)≤v ∧ v<A ∧ -(((8*h)^10:Nat):Int)≤v ∧ v≤((20*h:Nat):Int) := by
  have m := lin_le_pow k hk
  rw [← hh] at m
  have n := lin_le_pow h (by omega)
  rw [← ha] at n
  have e : 2^(k+1)=2*h := by rw [Nat.pow_succ,← hh];omega
  have a := pow2_mono (by omega : (k+1)*3+1≤h)
  rw [Nat.pow_succ, Nat.pow_mul,e,← ha] at a
  have b : (8*h)^3=64*(2*h)^3 := by
    rw [show 8*h=4*(2*h) by omega,Nat.mul_pow]
  have c := Nat.pow_le_pow_right (by omega : 0<8*h) (by decide : 3≤(10:Nat))
  have d := Nat.pow_le_pow_right (by omega : 0<8*h) (by decide : 1≤(10:Nat))
  rw [Nat.pow_one] at d
  by_cases z : j=0
  · subst j
    simp only [signedSeg]
    omega
  obtain ⟨p,q⟩ := rows_dom k h A B hh ha rev (by omega) y low up j (by omega) hj
  have f := rev h j (by omega)
  have g := asc (k+1) (by omega) (j-1)
  rw [e] at g
  dsimp only
  omega

/-- One common signed output for the full A rows. -/
theorem rowEnd {k h A B : Nat} (hk : 10≤k) (hh : h=2^k) (ha : A=2^h)
    (rev : RevBound 1 k B) (small : B≤2*k) (pe : Pe 1 h)
    (y : Int) (low : -(h:Int)-1≤y) (up : y≤(h:Int)+B) :
    signedSeg h 1 0 A y=signedRun h 1 (2^(h/2)) 0 := by
  have m := lin_le_pow k hk
  rw [← hh] at m
  let t := 2^(h/2)
  have u : t≤A := by rw [ha];exact pow2_mono (by omega : h/2≤h)
  have z := bounds hk hh ha rev small y low up (A-t) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self u] at z
  have e := pe _ 0 z.2.2.1 z.2.2.2 (by omega) (by omega)
  have f := signedSeg_split h 1 0 t (A-t) y
  rw [Nat.add_sub_of_le u,Nat.zero_add] at f
  rw [f,← signedRun_eq_seg]
  exact e

/-- The common output can lie beyond the boundary. Only the inputs to
    the A successive steps are required to lie below (P+1) A². -/
theorem lastRows {k h A B c P : Nat} (hk : 10≤k) (hh : h=2^k) (ha : A=2^h)
    (rev : RevBound 1 k B) (small : B≤2*k) (pe : Pe 1 h)
    (hp : P+1=2^(c+1)) (hc : c+1+h=A) :
    ∃ z, ∀ x : Nat, P*A*A≤x+h+1 → x≤P*A*A+h+B →
      iter DR.step A x=z ∧ ∀ j<A, iter DR.step j x < (P+1)*A*A := by
  let v := signedRun h 1 (2^(h/2)) 0
  refine ⟨(((P*A*A+A*A:Nat):Int)+v).toNat,?_⟩
  intro x l u
  let y := (x:Int)-(P*A*A:Nat)
  have low : -(h:Int)-1≤y := by unfold y;omega
  have up : y≤(h:Int)+B := by unfold y;omega
  have bound := bounds hk hh ha rev small y low up
  have run := phys_rows c h P x y hp (by omega) (by rw [← ha];unfold y;omega)
    (by
      rw [← ha]
      intro i hi
      have t := bound i (by omega)
      exact ⟨t.1,t.2.1⟩)
  rw [← ha] at run
  constructor
  · have e := run A (by omega)
    rw [Nat.sub_self,rowEnd hk hh ha rev small pe y low up] at e
    unfold v
    omega
  intro j hj
  have t := bound j (by omega)
  have g := run j (by omega)
  have a := Nat.mul_le_mul_right A hj
  rw [Nat.succ_mul] at a
  rw [Nat.succ_mul,Nat.add_mul]
  omega

end Classification.Binary
