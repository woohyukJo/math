import ZeroCycle.Short.SecondWord
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem space {k : Nat} (hk : 10000≤k) :
    2*(D*k)+k < R.W (R.param k) ∧ R.W (R.param k) < b^k := by
  have u := R.clockLarge (by omega : 5*(k/6+1)≤k)
  have m := R.huge (k/6-1) (by omega)
  have l := R.base
  have d := Nat.mul_lt_mul_of_pos_left (show 4*k<b^(k/6-1) by omega) R.pos
  rw [Nat.mul_comm b (b^(k/6-1)),← Nat.pow_succ,show (k/6-1).succ=k/6 by omega] at d
  have q : b*(4*k)=D*(4*k)+4*k := by rw [l,Nat.succ_mul]
  rw [Nat.mul_left_comm D] at q
  have w := R.clockSmall (by omega : 5≤k)
  have e : R.W (R.param k)≤R.U (R.param k) :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ R.pos) (R.wordLength (by
      have := R.param_eq (by omega : 0<k)
      have := Nat.mul_le_mul_left D (by omega : 100≤k)
      omega : 100*D≤R.param k+1)).2.1
  have := R.pow_mono (by omega : k-1≤k)
  omega

theorem ascent {r K e : Nat} (he : e≤1) (eq : K+1 = D*b^(R.scale r)+e)
    (ih : R.Collapse (R.param (R.scale r)) 0) : R.Collapse K e := by
  let k := R.scale r
  let N := b^k
  let T := D*N
  change K+1=T+e at eq
  have p : b^R.B≤k := Nat.le_of_lt (R.scaleBig _).1
  have l := (R.veryBig k p).1
  have big := R.space l
  have d := R.low
  have q := R.base
  obtain ⟨U,ub,rev⟩ := R.special r
  change 2*U≤2*(D*k)+k at ub
  have setup : R.Setup k N D T K e U :=
    ⟨by omega,rfl,.inr rfl,rfl,he,by omega,by omega,
      ⟨N,by unfold T at *;omega⟩,rev,by unfold N;omega⟩
  obtain ⟨H,V,J,z⟩ := R.towerSize k p
  apply R.copyCollapse setup ih (by omega)
  intro y tr
  have g := mainTrack tr
  have f := outerTrack tr
  have h := f.firstEnd z (by omega) rfl
  have eq1 : (2*D+1)*N-T=T+N := by unfold T;rw [Nat.succ_mul,Nat.mul_assoc];omega
  rw [eq1] at h
  have t := g.secondEnd z (by omega) rfl ub (by simpa only [Nat.sub_zero] using h)
  rw [Nat.add_sub_cancel_left] at t
  obtain ⟨A,W,fw,floor,_,hw,_,sm⟩ := z.window
  change W+1<N at sm
  have bnd := tailBound tr (fw (D-1)) (by omega) (by omega) (by omega)
  intro i hi
  have := bnd i hi
  change W+1<N at sm
  omega

theorem signed (r : Nat) : R.Collapse (R.param (R.scale r)) 0 ∧
    R.Collapse (D*b^(R.scale r)) 1 := by
  have odd (j : Nat) : R.Collapse (R.param (R.scale j)) 0 := by
    induction j with
    | zero => exact R.second
    | succ j ih =>
      rw [scale]
      exact R.ascent (by decide) (R.param_eq (R.pow_pos _)) ih
  exact ⟨odd r,R.ascent (by decide) rfl (odd r)⟩

end ZeroCycle.Short.Radix
