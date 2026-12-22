import Quaternary.Targets
namespace Quaternary

def N (h : Nat) := ones (drift h) * 4^(2*h+2)
def X (r : Nat) := N (scale (r+1)) + 5*width (scale (r+1))

theorem localTargets (r : Nat) :
    let h := scale (r+1)
    ∀ x ≤ 3*width h, ∃ j < 3, ∃ v < 4^(2*h+2),
      Reaches (drift h) x v ∧ Reaches (drift h) (5*width h+j) v := by
  intro h x hx
  have hh : 250 ≤ h := by have := scaleLower (r+1); unfold h;omega
  obtain ⟨i,hi,e⟩ := driftEntry (by omega : 12 ≤ h) hx
  obtain ⟨y,hy,g⟩ := through r i hi
  obtain ⟨b,j,hj,u⟩ := coverTargets hh (lastBounds r) (signed r).2 y hy
  refine ⟨j,hj,post h y,b,reaches_trans e (reaches_trans g ⟨4^h,rfl⟩),?_⟩
  rw [u]
  exact ⟨4^h,by unfold post;rw [atAnchor]⟩

theorem prefixTargets (r : Nat) (x : Nat) (hx : 0 < x) (hu : x ≤ N (scale (r+1))) :
    ∃ j < 3, Meet x (X r+j) := by
  let h := scale (r+1)
  let d := drift h
  let L := 2*h+2
  have hh : 250 ≤ h := by have := scaleLower (r+1); unfold h;omega
  have a := linear h (by omega)
  obtain ⟨w,l,_⟩ := ones_spec d
  have bound (i : Nat) (hi : i<N h) : s i+0 ≤ 3*width h+1 := by
    have q : i < 4^(d+L) := by
      rw [Nat.pow_add]
      exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right _ (Nat.le_of_lt l))
    have := s_le_of_lt_pow _ _ q
    have t := Nat.le_mul_of_pos_left (4^h) (by omega : 0<4^h)
    unfold d L drift width at *
    omega
  obtain ⟨z,hz,f⟩ := entry (Or.inr hx) hu bound
  obtain ⟨j,hj,v,hv,p,q⟩ := localTargets r z hz
  have c : 0+s (ones d)=d := by omega
  change Reaches d z v at p
  change Reaches d (5*width h+j) v at q
  rw [← c] at p q
  obtain ⟨i,hi⟩ := reaches_trans f (reaches_prefix p hv)
  obtain ⟨m,hm⟩ := reaches_prefix q hv
  refine ⟨j,hj,i,m,?_⟩
  unfold X
  rw [Nat.add_assoc]
  exact hi.trans hm.symm

theorem coversScale (r : Nat) (x : Nat) (hx : 0<x) (hu : x ≤ r) :
    ∃ j < 3, Meet x (X r+j) := by
  apply prefixTargets r x hx
  let h := scale (r+1)
  have hh : 250+(r+1) ≤ h := scaleLower (r+1)
  have a := linear h (by omega)
  have d : 0 < ones (drift h) := by
    have := (ones_spec (drift h)).2.2
    unfold drift at *
    omega
  have p := grows (2*h+2)
  have b := Nat.le_mul_of_pos_left (4^(2*h+2)) d
  change x ≤ ones (drift h) * 4^(2*h+2)
  omega

theorem powMod (h : Nat) : 4^h % 3 = 1 := by
  induction h with
  | zero => decide
  | succ h ih => rw [Nat.pow_succ];omega

theorem Xmod (r : Nat) : X r % 3 = 1 := by
  let h := scale (r+1)
  have t : 250 ≤ h := by have := scaleLower (r+1);unfold h;omega
  have p := linear h (by omega)
  have a := (ones_spec (drift h)).1
  have b := digitMod (ones (drift h))
  rw [a] at b
  have c : drift h%3=2 := by unfold drift; have := powMod h;omega
  change (ones (drift h)*4^(2*h+2)+5*(4^h*4^h))%3=1
  rw [Nat.add_mod,Nat.mul_mod (ones _),powMod,Nat.mul_mod 5,Nat.mul_mod (4^h),powMod]
  omega

end Quaternary
