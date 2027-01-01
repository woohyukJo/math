import Classification.General.RadixCycle

/-! Shift through the power of two, negate the common residue and rotate to the minimum representative. Neither the radix nor the phase period is bounded by a table. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t R : Nat}

theorem minimum {P : Nat → Prop} (some : ∃ y, P y) : ∃ y, P y ∧ ∀ v, P v → y≤v := by
  obtain ⟨y,mem⟩ := some
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases better : ∃ j<y, P j
    · obtain ⟨j,left,h⟩ := better
      exact ih j left h
    exact ⟨y,mem,fun v pv => Nat.le_of_not_gt (fun lt => better ⟨v,lt,pv⟩)⟩

theorem multiply_period (hm : m%2=1) (hD : D=2^α*m) (div : 2^α∣x) :
    ∃ p, LeastKey D x x p ∧ p≤m := by
  obtain ⟨u,rfl⟩ := div
  obtain ⟨p,old,bound,_⟩ := cycle_period hm u
  have eq (j : Nat) : 2^j*(2^α*u)%D=(2^α*u)%D ↔ 2^j*u%m=u%m := by
    rw [hD,Nat.mul_left_comm,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
    exact ⟨Nat.eq_of_mul_eq_mul_left (by exact Nat.pow_pos (by decide : 0<2)),
      fun h => congrArg (fun i => 2^α*i) h⟩
  exact ⟨p,⟨old.pos,(eq _).mpr old.hit,fun n l e => old.least n l ((eq n).mp e)⟩,bound⟩

theorem of_period (hb : 3≤b) (pos : 0<x) (small : x<b-1) (per : LeastKey (b-1) x x p) :
    ∃ c : Orbit b, c.len=p ∧ ∃ j<c.len, c.atIndex j=x := by
  let f := fun j => 2^j*x%(b-1)
  obtain ⟨y,⟨j,rfl⟩,least⟩ := minimum (P:=fun y => ∃ j, f j=y) ⟨_,0,rfl⟩
  have rotate (i : Nat) : 2^i*f j%(b-1)=f (i+j) := by
    unfold f;rw [Nat.mul_mod_mod,Nat.pow_add,Nat.mul_assoc]
  have width : f j<b-1 := Nat.mod_lt _ (by omega)
  have turn : 2^p*f j%(b-1)=f j%(b-1) := by
    rw [rotate,Nat.add_comm p j,Nat.mod_eq_of_lt width]
    unfold f
    simpa using return_add per.hit j 1
  have label : LeastKey (b-1) (f j) (f j) p := by
    refine ⟨per.pos,turn,?_⟩
    intro i ip hit
    rw [rotate,Nat.mod_eq_of_lt width,Nat.add_comm i j] at hit
    have eq := cancel per (t:=j) (i:=i) (j:=0) (by rwa [Nat.add_zero])
    rw [Nat.zero_mod] at eq
    exact Nat.le_of_dvd ip (Nat.dvd_of_mod_eq_zero eq)
  let t := p*j-j
  have back : 2^t*f j%(b-1)=x := by
    have := Nat.le_mul_of_pos_left j per.pos
    rw [rotate,show t+j=0+p*j by unfold t;omega]
    unfold f
    rw [return_add per.hit,Nat.pow_zero,Nat.one_mul,Nat.mod_eq_of_lt small]
  have positive : 0<f j := by
    by_cases zero : f j=0
    · rw [zero,Nat.mul_zero,Nat.zero_mod] at back;omega
    omega
  refine ⟨⟨f j,p,hb,positive,width,label,fun i => least _ ⟨i+j,(rotate i).symm⟩⟩,rfl,
    t%p,Nat.mod_lt _ per.pos,?_⟩
  exact (return_mod turn t).trans back

theorem cover (hb : 3≤b) (hD : b-1=2^α*m) (hm : m%2=1)
    (high : (term b e x α+e)%(b-1)≠0) :
    ∃ c : Orbit b, c.len≤m ∧ ∃ j<c.len,
      c.atIndex j+(term b e x α+e)%(b-1)=b-1 := by
  let y := (term b e x α+e)%(b-1)
  have fit : y<b-1 := Nat.mod_lt _ (by omega)
  have pos : 0<y := Nat.pos_of_ne_zero high
  have div : 2^α∣y := by
    unfold y
    rw [shifted (by omega : 2≤b),hD,Nat.mul_mod_mul_left]
    exact Nat.dvd_mul_right _ _
  have mul := Nat.dvd_sub (show 2^α∣b-1 by rw [hD];exact Nat.dvd_mul_right _ _) div
  obtain ⟨p,least,size⟩ := multiply_period hm hD mul
  obtain ⟨c,eq,j,l,found⟩ := of_period hb (by omega) (by omega) least
  exact ⟨c,by omega,j,l,by change c.atIndex j+y=b-1;omega⟩

end Classification.General.Radix
