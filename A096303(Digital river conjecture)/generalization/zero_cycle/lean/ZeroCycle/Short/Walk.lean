import ZeroCycle.Short.DigitKernel
namespace ZeroCycle.Short

def scan (g : Nat → Nat → Nat) (U : Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | n+1, i, x => if U<x then U+1 else scan g U n (i+1) (g i x)

def fstep (d H e c : Nat) (lag : Bool) (i x : Nat) : Nat :=
  let y := if lag then min x (i-d) else x
  max H (upper d (d+1) y (i+c+1-e)+e-(ds (d+1) i+c))

def B (d : Nat) := (d+1)^3
def cap (d : Nat) := B d+(d+1)^2+(d+1)

def middle (d i x : Nat) :=
  max (if i<d then B d+1 else 0) (fstep d (28*d) 0 1 false i x)

def length (d : Nat) := if d=5 then 40 else (d+1)^2+2*(d+1)
def entry (d : Nat) := d*(if d=5 then 6 else 9)

def fcheck (d : Nat) :=
  decide (scan (fstep d (28*d) 0 0 false) (cap d) (B d) 0 (28*d) ≤ B d+1) &&
  decide (scan (fstep d (28*d) 1 0 true) (cap d) (B d) 0 (28*d) ≤ 28*d) &&
  decide (scan (fstep d (entry d) 1 0 false) (cap d) (B d-length d) (length d) (entry d) ≤ 28*d) &&
  decide (scan (middle d) (cap d) (B d) 0 (B d+1) ≤ B d+1) &&
  decide (scan (fstep d (28*d) 0 d false) (2*B d) (B d) 0 (cap d) ≤ 28*d) &&
  decide (scan (fstep d (28*d) 0 (d-1) false) (2*B d) (B d) 0 (cap d) ≤ 28*d)

def rstep (d H c N i x : Nat) :=
  let j := N-1-i
  max H (upper d (d+1) x (j+d-c-1)+c-ds (d+1) j)

def rcheck (d : Nat) :=
  let M := (d+1)^2
  let low := M+4*d-3
  decide (scan (rstep d M 0 M) low M 0 low ≤ low) &&
  decide (scan (rstep d M 1 M) (2*M+2*d) M 0 low ≤ 2*M+2*d) &&
  decide (scan (rstep d (2*M) 0 (B d)) (4*M) (B d) 0 (4*M) ≤ 4*M) &&
  decide (scan (rstep d (2*M) 1 (B d)) (2*B d) (B d) 0 (4*M) ≤ 2*B d)

def Walk (g : Nat → Nat → Nat) (U i t x y : Nat) :=
  ∃ f : Nat → Nat, f i=x ∧ f t≤y ∧ (∀ j, i≤j → j≤t → f j≤U) ∧
     ∀ j, i≤j → j<t → f (j+1)=g j (f j)

theorem scan_ok {g : Nat → Nat → Nat} {U n i t x y : Nat}
    (h : scan g U n i x≤y) (s : y≤U) (e : i+n=t) : Walk g U i t x y := by
  induction n generalizing i x with
  | zero =>
    rw [scan] at h
    exact ⟨fun _ => x,rfl,h,fun _ _ _ => Nat.le_trans h s,fun _ _ _ => by omega⟩
  | succ n ih =>
    rw [scan] at h
    split at h
    · omega
    obtain ⟨f,a,b,c,d⟩ := ih h (by omega)
    refine ⟨fun j => if j=i then x else f j,by simp,by simp [show t≠i by omega,b],?_,?_⟩
    · intro j l u;dsimp;split
      · omega
      exact c _ (by omega) u
    intro j l u
    dsimp
    rw [if_neg (by omega : j+1≠i)]
    by_cases p : j=i
    · subst j;simp [a]
    rw [if_neg p]
    exact d j (by omega) u

end ZeroCycle.Short
