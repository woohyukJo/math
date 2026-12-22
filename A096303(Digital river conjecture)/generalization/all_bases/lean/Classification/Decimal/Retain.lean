import Classification.Decimal.Lower
namespace Classification.Decimal.Ascend

variable {h i x j y C c : Nat}

theorem Path.same (p : Path c i x i y) : y=x := by
  cases p with
  | refl => rfl
  | step _ r => have := r.order;omega

theorem Path.unique {z : Nat} (a : Path c i x j y) (b : Path c i x j z) : y=z := by
  induction a with
  | refl => exact b.same.symm
  | @step i x y j w e r ih =>
    cases b with
    | refl => have := r.order;omega
    | step f t =>
      rw [Nat.add_right_cancel (e.trans f.symm)] at ih
      exact ih t

def Upper (h i x : Nat) := ∀ j y, Path 2 i x j y → j≤10^h-10000 →
  y<10^h ∧ (j=10^h-10000 → y≤10^h-10000+44)

/-- Complement time against the full power, including hits more than
    one short word before the selected clock. -/
theorem retained (room : 20000≤10^h) (target : C=10^h-10000)
    (up : Upper h i x) (p : Path 2 i x j y) (time : j≤C) (start : C≤y) :
    ∃ z, Path 2 i x C z ∧ C≤z+225 ∧ z≤C+44 := by
  obtain ⟨f,g⟩ := medium (-1) (by decide)
  have size : 10000≤C := by omega
  have above {k v : Nat} (hk : k<10^h) (fit : v<10^h)
      (low : C≤v+1+f (10^h-k)) :
      ∃ w, w+D.s k=v+D.s v+2 ∧ C≤w+1+f (10^h-(k+1)) := by
    let n := 10^h-(k+1)
    have clock : D.s k+D.s n=9*h := by
      have t : D.s (10^h-1-n)+D.s n=9*h :=
        D.complement h n (by change n<10^h;unfold n;omega)
      rw [show 10^h-1-n=k by unfold n;omega] at t
      exact t
    rw [show 10^h-k=n+1 by unfold n;omega] at low
    have := (g n).1
    have := (g n).2.1
    have := (g (n+1)).2.1
    suffices C+D.s k≤v+D.s v+2+1+f n by
      exact ⟨v+D.s v+2-D.s k,by omega,by change C≤_+1+f n;omega⟩
    by_cases top : C≤v
    · have d : D.s v+D.s (10^h-1-v)=9*h := by
        have w : D.s (10^h-1-(10^h-1-v))+D.s (10^h-1-v)=9*h :=
          D.complement h _ (by change _<10^h;omega)
        rw [show 10^h-1-(10^h-1-v)=v by omega] at w
        exact w
      have : D.s (10^h-1-v)≤36 := D.lowDigits 4 _ (by change _<10000;omega)
      omega
    let r := C-1-v
    have le : r≤f (n+1) := by unfold r;omega
    have b := (g n).2.2 r le (by intro;contradiction)
    unfold ZeroCycle.Short.Radix.F at b
    have d : 9*h≤D.s v+D.s r+1 := by
      let q := 10^h-C
      have lim : q=10000 := by unfold q;omega
      have t : D.s (10^h-1-(q+r))+D.s (q+r)=9*h :=
        D.complement h _ (by change q+r<10^h;unfold r q;omega)
      rw [show 10^h-1-(q+r)=v by unfold r q;omega] at t
      have digit : D.s q≤1 := by
        rw [lim,show D.s 10000=1 from D.powSum 4];decide
      have := D.subadd q r
      omega
    unfold r at *;omega
  suffices run : ∀ n k v, k+n=C → Path 2 i x k v → C≤v+1+f (10^h-k) →
      ∃ z, Path 2 i x C z ∧ C≤z+225 ∧ z≤C+44 from
    run (C-j) j y (by omega) p (by omega)
  intro n
  induction n with
  | zero =>
    intro k v e path low
    rw [Nat.add_zero] at e
    subst k
    have := (g (10^h-C)).2.1
    have b := (up C v path (by omega)).2 target
    exact ⟨v,path,by omega,by omega⟩
  | succ n ih =>
    intro k v clock path low
    have ok := (up k v path (by omega)).1
    obtain ⟨w,e,t⟩ := above (by omega) ok low
    exact ih (k+1) w (by omega) (path.trans (.step e (.refl _ _))) t

end Classification.Decimal.Ascend
