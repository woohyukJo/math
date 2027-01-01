import Classification.General.RadixPlacement

/-! Read a stable cycle backwards from any index. The inverse condition is the finite list of ordinary equations preceding a zero lead. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t R a f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

def Orbit.back (c : Orbit b) (i j : Nat) :=
  c.atIndex (i+c.len*(j+1)-j)

theorem Orbit.reverseAt (c : Orbit b) (l : j≤k) :
    c.back (i+k) j=c.atIndex (i+(k-j)) := by
  apply c.index_eq.mpr
  rw [show i+k+c.len*(j+1)-j=i+(k-j)+c.len*(j+1) by omega,Nat.add_mul_mod_self_left]

theorem Orbit.rev_zero (c : Orbit b) (i : Nat) : c.back i 0=c.atIndex i := by
  simpa using c.reverseAt (i:=i) (Nat.le_refl 0)

theorem Orbit.rev_cycle (c : Orbit b) (i j : Nat) :
    c.back i (j+c.len)=c.back i j := by
  have old : j≤c.len*(j+1) := Nat.le_trans (Nat.le_succ j)
    (Nat.le_mul_of_pos_left _ c.period.pos)
  have extra : c.len≤c.len*c.len := Nat.le_mul_of_pos_left _ c.period.pos
  apply c.index_eq.mpr
  rw [show j+c.len+1=j+1+c.len by omega,Nat.mul_add,
    show i+(c.len*(j+1)+c.len*c.len)-(j+c.len)=i+c.len*(j+1)-j+c.len*(c.len-1) by
      rw [Nat.mul_sub,Nat.mul_one];omega,Nat.add_mul_mod_self_left]

theorem Orbit.reverse_eq (c : Orbit b) (i j : Nat) :
    c.atIndex (i+c.len*(j+1+1)-(j+1)+1)=c.back i j := by
  have := Nat.le_mul_of_pos_left (j+1) c.period.pos
  apply c.index_eq.mpr
  rw [show i+c.len*(j+1+1)-(j+1)+1=i+c.len*(j+1)-j+c.len by
    rw [Nat.mul_succ c.len (j+1)];omega,Nat.add_mod_right]

theorem Orbit.reverse_step (c : Orbit b) (i j : Nat) :
    (2*c.back i (j+1)<b-1 ∧ c.back i j=2*c.back i (j+1)) ∨
    (b-1<2*c.back i (j+1) ∧ c.back i j+(b-1)=2*c.back i (j+1)) := by
  have step := c.step (i+c.len*(j+1+1)-(j+1))
  rw [c.reverse_eq] at step
  exact step

def Inverse (c : Orbit b) (i a n : Nat) :=
  ∃ V : Nat → Nat,
    (∀ j≤n, (V j+c.back i j)%(b-1)=(a-1+j)%(b-1)) ∧
    V 0+digits b (V 0)+1≤b-1+a ∧
    ∀ j<n, V (j+1)+digits b (V (j+1))=V j+(b-1)+a+digits b (j+1)

theorem Inverse.shorter (e : Inverse c i a n) (le : k≤n) : Inverse c i a k := by
  obtain ⟨V,mod,small,step⟩ := e
  exact ⟨V,fun _ h => mod _ (by omega),small,fun _ h => step _ (by omega)⟩

def State (b a j f v z : Nat) :=
  v+(b-1)*z+1+f=b*(j+a)

theorem State.initial (hb : 257≤b) (low : 6≤a) (cap : 2*a≤b+4)
    (bounds : 1≤f ∧ f<b-1) (price : v+digits b v+1≤b-1+a)
    (mod : (v+f)%(b-1)=(a-1)%(b-1)) :
    ∃ z, State b a 0 f v z ∧ a-1≤z ∧ z≤a ∧
      (a≤f → z=a-1 ∧ b-1+a≤2*f+1) ∧ (a=f+1 → z=a) := by
  rw [Nat.mod_eq_of_lt (by omega : a-1<b-1)] at mod
  have eq : v+f=a-1 ∨ v+f=(b-1)+(a-1) := by
    by_cases small : v+f<b-1
    · rw [Nat.mod_eq_of_lt small] at mod;omega
    rw [Nat.mod_eq_sub_mod (by omega : b-1≤v+f)] at mod
    by_cases mid : v+f-(b-1)<b-1
    · rw [Nat.mod_eq_of_lt mid] at mod;omega
    rw [Nat.mod_eq_sub_mod (by omega : b-1≤v+f-(b-1)),
      Nat.mod_eq_of_lt (by omega : v+f-(b-1)-(b-1)<b-1)] at mod
    omega
  have cost : b*a=(b-1)*a+a := by
    rw [← Nat.succ_mul,show (b-1).succ=b by omega]
  rcases eq with direct|wrap
  · exact ⟨a,by unfold State;rw [Nat.zero_add];omega,by omega,by omega,by omega,by omega⟩
  have paid : b-1≤(b-1)*a := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨a-1,?_,by omega,by omega,?_,?_⟩
  · rw [State,Nat.zero_add,Nat.mul_sub,Nat.mul_one];omega
  · intro le
    rw [digits_small (by omega) v (by omega)] at price;omega
  intro same
  rw [digits_small (by omega) v (by omega)] at price;omega

end Classification.General.Radix
