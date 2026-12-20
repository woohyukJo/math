import ZeroCycle.Short.Walk
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def Flow (c l n : Nat) (v : Nat → Nat) :=
  ∀ i, l ≤ i → i < n → v (i+1)+R.s i+c=R.F (v i)

def Aligned (c l n : Nat) (v : Nat → Nat) :=
  ∀ i, l ≤ i → i ≤ n → R.EqD (v i) ((i:Int)+c+1)

def Word (H U n : Nat) (aligned : Bool) :=
  ∀ (c l t : Nat) (v : Nat → Nat), l≤t → t≤n → v l≤H →
    R.Flow c l t v → (aligned=true → R.Aligned c l t v) →
    v t≤U ∧ (t=n → v t≤H)

def Diagonal (l n : Nat) (v : Nat → Nat) :=
  ∀ i, l≤i → i<n → v (i+1)+R.s i = R.F (v i)+1
def InPhase (l n : Nat) (v : Nat → Nat) :=
  ∀ i, l≤i → i≤n → R.EqD (v i) i

def ceiling := R.B+R.M+b

theorem size : R.H<R.B ∧ R.B+1≤R.ceiling ∧ R.ceiling≤2*R.B ∧ 2*R.B<b^4 ∧
    R.cutoff≤R.B ∧ D*R.p₀≤R.H := by
  have := R.Blarge
  have := R.Llarge
  have := R.squareLarge
  have := R.Hbounds
  have := R.base
  have := R.low
  unfold cutoff p₀ ceiling H at *
  split <;> omega

structure Part (e c l t : Nat) (v : Nat → Nat) : Prop where
  phase : ∀ i, l≤i → i<t → R.EqD (v i) ((i:Int)+c+1-e)
  step : ∀ i, l≤i → i<t → v (i+1)+R.s i+c≤R.F (v i)+e

theorem compare {e c l t H U a X Y : Nat} {v : Nat → Nat} {lag : Bool}
    (tr : R.Part e c l t v) (le : l≤t) (endp : t≤R.B)
    (start : a≤l) (init : v l≤H) (low : H≤X) (he : e≤1)
    (strict : lag=true → ∀ i, l≤i → i<t → v i+D≤i)
    (sm : U≤2*R.B)
    (word : Walk (fstep D H e c lag) U a R.B X Y) :
    v t≤U ∧ (t=R.B → v t≤Y) := by
  obtain ⟨f,p,q,r,w⟩ := word
  have aux (i : Nat) (hi : l≤i) (hu : i≤t) : v i≤f i := by
    induction hi with
    | refl =>
      by_cases z : l=a
      · subst l;omega
      have m := w (l-1) (by omega) (by omega)
      rw [show l-1+1=l by omega] at m
      dsimp only [fstep] at m
      omega
    | @step i hi ih =>
      change l≤i at hi
      have a := tr.phase i hi hu
      have st := tr.step i hi hu
      let y := if lag then min (f i) (i-D) else f i
      have hx : v i≤y := by
        have := ih (by omega)
        unfold y
        split
        next z => have := strict z i hi hu;omega
        omega
      have top := r i (by omega) (by omega)
      have sy : y<b^4 := by have := R.size;unfold y;split <;> omega
      rw [show (i:Int)+c+1-e=((i+c+1-e:Nat):Int) by omega] at a
      have z := R.upper_ok a hx sy
      change v (i+1)≤f (i+1)
      rw [w i (by omega) (by omega)]
      dsimp only [fstep]
      rw [← R.base,R.ds_eq i (by have := R.size;omega)]
      unfold y at z
      omega
  have := aux t le (by omega)
  exact ⟨by have := r t (by omega) (by omega);omega,by intro h;subst t;omega⟩

theorem Part.shift {R : Radix} {e c l t j : Nat} {v : Nat → Nat}
    (tr : R.Part e (c+j) l t v) : R.Part e c (l+j) (t+j) (fun i => v (i-j)) := by
  constructor
  · intro i hi hu
    have p := tr.phase (i-j) (by omega) (by omega)
    rw [show ((i-j:Nat):Int)+(c+j:Nat)+1-e=(i:Int)+c+1-e by omega] at p
    exact p
  intro i hi hu
  have w := tr.step (i-j) (by omega) (by omega)
  have s := R.addSmall (i-j) j
  rw [Nat.sub_add_cancel (by omega)] at s
  rw [show i+1-j=i-j+1 by omega]
  omega

end ZeroCycle.Short.Radix
