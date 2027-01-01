import Classification.General.RadixRingClosed

/-! A constant run of either binary digit has length less than R. Starting at any index, a last zero is reached in fewer than 2R positions. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

namespace Run
variable {P : Nat → Prop}

def Last (c : Orbit b) (i : Nat) :=
  2*c.atIndex i<b-1 ∧ b-1<4*c.atIndex i

theorem tiny (hb : 257≤b) (large : b-1≤2^R) : 8≤R := by
  apply Nat.le_of_not_gt;intro bad
  have step := Nat.pow_le_pow_right (by decide : 0<2) (by omega : R≤7)
  rw [show 2^7=128 by rfl] at step;omega

theorem first_zero (c : Orbit b) (large : b-1≤2^R) (i : Nat) :
    ∃ k<R, 2*c.atIndex (i+k)<b-1 := by
  apply Classical.byContradiction;intro none
  have walk (k : Nat) (l : k≤R) :
      2^k*(b-1-c.atIndex i)+c.atIndex (i+k)=b-1 := by
    induction k with
    | zero =>
      have := c.bounds i
      rw [Nat.pow_zero,Nat.one_mul,Nat.add_zero];omega
    | succ k ih =>
      have := ih (by omega)
      have next := c.step (i+k)
      have h : ¬2*c.atIndex (i+k)<b-1 := fun v => none ⟨k,l,v⟩
      rw [Nat.pow_succ',Nat.mul_assoc,show i+k.succ=i+k+1 by omega];omega
  have := walk R (Nat.le_refl _)
  have := c.bounds i
  have := c.bounds (i+R)
  have := Nat.le_mul_of_pos_right (2^R) (by omega : 0<b-1-c.atIndex i)
  omega

theorem final_zero (large : b-1≤2^R) (start : 2*c.atIndex i<b-1) :
    ∃ k<R, Last c (i+k) ∧ ∀ j≤k, 2*c.atIndex (i+j)<b-1 := by
  have some : ∃ n, R≥n ∧ b-1<2*c.atIndex (i+n) := by
    apply Classical.byContradiction;intro none
    have walk (k : Nat) (l : k≤R) : c.atIndex (i+k)=2^k*c.atIndex i := by
      induction k with
      | zero => simp
      | succ k ih =>
        have := ih (by omega)
        have step := c.step (i+k)
        have low : ¬b-1<2*c.atIndex (i+k) := fun v => none ⟨k,by omega,v⟩
        rw [Nat.pow_succ',Nat.mul_assoc,show i+k.succ=i+k+1 by omega];omega
    have := walk R (Nat.le_refl _)
    have := c.bounds (i+R)
    have := Nat.le_mul_of_pos_right (2^R) (c.bounds i).1
    omega
  obtain ⟨n,⟨le,high⟩,least⟩ := minimum some
  have nz : n≠0 := by intro eq;rw [eq,Nat.add_zero] at high;omega
  have all (j : Nat) (r : j<n) : 2*c.atIndex (i+j)<b-1 := by
    rcases c.step (i+j) with l|h
    · exact l.1
    exact (Nat.not_le.mpr r (least j ⟨by omega,h.1⟩)).elim
  have low := all (n-1) (by omega)
  have step := c.step (i+(n-1))
  rw [show i+(n-1)+1=i+n by omega] at step
  exact ⟨n-1,by omega,⟨low,by omega⟩,fun _ h => all _ (by omega)⟩

theorem first_last (c : Orbit b) (large : b-1≤2^R) (i : Nat) :
    ∃ j, i≤j ∧ j<i+2*R ∧ Last c j := by
  obtain ⟨k,left,low⟩ := first_zero c large i
  obtain ⟨n,right,found,_⟩ := final_zero large low
  exact ⟨_,by omega,by omega,found⟩

theorem Last.next (last : Last c i) (large : b-1≤2^R) :
    ∃ d, 2≤d ∧ d≤R ∧ Gap c i d := by
  obtain ⟨d,⟨pos,endAt⟩,first⟩ := minimum (P:=fun d => 1≤d ∧ 2*c.atIndex (i+d)<b-1)
    ⟨c.len,c.period.pos,by rw [c.add_len];exact last.1⟩
  have gap : Gap c i d := by
    refine ⟨pos,last.1,endAt,?_⟩
    intro j l r
    have low : ¬2*c.atIndex (i+j)<b-1 := fun h => Nat.not_le.mpr r (first j ⟨l,h⟩)
    have := c.step (i+j);omega
  have lower := last.1
  have upper := last.2
  have step := c.step i
  have d2 : 2≤d := by
    by_cases e' : d=1
    · subst d;omega
    omega
  have eq := gap.cost
  have := c.bounds (i+d)
  have := Nat.le_mul_of_pos_right (2^(d-1)) (by omega : 0<b-1-2*c.atIndex i)
  have le : d≤R := by
    apply Nat.le_of_not_gt; intro gt
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : R≤d-1);omega
  exact ⟨d,d2,le,gap⟩
end Run

end Classification.General.Radix
