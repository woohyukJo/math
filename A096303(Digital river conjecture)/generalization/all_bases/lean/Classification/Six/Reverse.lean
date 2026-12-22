import Classification.Six.Defs

namespace Classification.Six

def rowEnd (q : Nat) := 6*q+dig q+10

def roof (x : Nat) :=
  if x<6 then 2*x else
    max (x+dig x) (max (rowEnd (x/6-1)) (max (rowEnd (x/6-2))
      (max (rowEnd (x/6-3)) (rowEnd (x/6-4)))))

theorem roofBound {x v : Nat} (le : x≤v) (lim : v<1296) : x+R.s x≤roof v := by
  rw [roof];split
  · rw [R.small x (by change _<6;omega)];omega
  have h : R.s x=R.s (x/6)+x%6 := R.s_div _
  have k : R.s v=R.s (v/6)+v%6 := R.s_div _
  have full : x+R.s x≤rowEnd (x/6) := by
    unfold rowEnd
    rw [← digEq (x/6) (by omega)]
    omega
  have g : R.s x≤20 := R.lowDigits 4 x (by change _<1296;omega)
  rw [← digEq v (by omega)]
  by_cases small : x+R.s x≤v+R.s v
  · exact Nat.le_trans small (Nat.le_max_left _ _)
  have sep : x/6=v/6-1 ∨ x/6=v/6-2 ∨ x/6=v/6-3 ∨ x/6=v/6-4 := by
    by_cases eq : x/6=v/6
    · rw [eq] at h;omega
    omega
  rcases sep with e|e|e|e <;> rw [e] at full <;> omega

namespace ReverseWord
set_option Elab.async false

def next (H M a b i v : Nat) := max H (max M (roof v)+a-(b+dig i))
def check (H M a b V : Nat) : Nat → Nat → Bool
  | 0,y => decide (y≤V)
  | j+1,y => decide (y≤V) && check H M a b V j (next H M a b j y)

variable {H M a b V N y : Nat}

theorem sound (h : check H M a b V N y=true) :
    ∃ f : Nat → Nat, f N=y ∧ (∀ i≤N, f i≤V) ∧
      ∀ i<N, f i=next H M a b i (f (i+1)) := by
  induction N generalizing y with
  | zero =>
    rw [check,decide_eq_true_eq] at h
    exact ⟨fun _ => y,rfl,fun _ _ => h,by intro;omega⟩
  | succ j ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨f,e,g,r⟩ := ih h.2
    let F := fun i => if i≤j then f i else y
    refine ⟨F,by unfold F;rw [if_neg (by omega)],?_,?_⟩
    · intro i _
      unfold F;split
      next l => exact g _ l
      exact h.1
    intro i hi
    rw [show F i=f i by unfold F;rw [if_pos (by omega)]]
    by_cases eq : i=j
    · subst i;rw [e,show F (j+1)=y by unfold F;rw [if_neg (by omega)]]
    rw [show F (i+1)=f (i+1) by unfold F;rw [if_pos (by omega)]]
    exact r i (by omega)

theorem periodic {n : Nat} (len : n≤5) (small : V<1296)
    (h : check H M a b V (6^n) V=true) :
    ∃ f : Nat → Nat, ∀ i, H≤f i ∧ f i≤V ∧ M+a≤f i+b+R.s i ∧
      ∀ x≤f (i+1), x+R.s x+a≤f i+b+R.s i := by
  obtain ⟨f,e,g,r⟩ := sound h
  let N := 6^n
  have pos : 0<N := R.pow_pos _
  have short : N≤7776 := R.pow_mono len
  refine ⟨fun i => f (i%N),?_⟩
  intro i
  dsimp only
  have bound : i%N<N := Nat.mod_lt i pos
  have d : R.s i=R.s (i/N)+R.s (i%N) := R.splitDigit i n
  have t := r _ bound
  rw [next,← digEq (i%N) (by omega)] at t
  refine ⟨by omega,g _ (Nat.le_of_lt bound),by omega,?_⟩
  intro x hx
  have upper : x≤f (i%N+1) := by
    by_cases last : i%N+1=N
    · rw [last,e];exact Nat.le_trans hx (g _ (Nat.le_of_lt (Nat.mod_lt _ pos)))
    have : (i+1)%N=i%N+1 := by rw [← Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega : i%N+1<N)]
    rw [← this];exact hx
  have := roofBound upper (Nat.lt_of_le_of_lt (g _ bound) small)
  omega

theorem raised {n : Nat} (len : n≤5) (small : V<1296)
    (h : check H 0 1 0 V (6^n) V=true) : R.Rev 1 H V false := by
  obtain ⟨f,g⟩ := periodic len small h
  intro c hc
  refine ⟨f,fun i => ⟨(g i).1,(g i).2.1,?_⟩⟩
  intro x hx _
  have := (g i).2.2.2 x hx
  change ((x+R.s x:Nat):Int)+c≤(f i:Int)+R.s i
  omega

set_option maxHeartbeats 2400000 in
theorem revOne : R.Rev 1 40 593 false :=
  raised (n:=4) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 16384 in
theorem revWide : R.Rev 1 216 1124 false :=
  raised (n:=5) (by decide) (by decide) (by decide +kernel)

theorem ceiling {m n : Nat} (len : n≤5) (small : cap m<1296) (top : 5*m≤M+2)
    (h : check 0 M 0 1 (cap m) (6^n) (cap m)=true) : ∃ f, Ceiling m f := by
  obtain ⟨f,g⟩ := periodic len small h
  refine ⟨f,fun j => (g j).2.1,fun j => ?_,?_⟩
  · have := (g j).2.2.1;omega
  exact fun j x le => (g j).2.2.2 x le

theorem small {m : Nat} (hm : 2≤m) (hi : m≤43) : ∃ f, Ceiling m f := by
  have small : cap m<1296 := by unfold cap;repeat' first | omega | split
  by_cases a : m=2
  · subst m;exact ceiling (M:=8) (n:=2) (by decide) small (by decide) (by decide +kernel)
  by_cases b : m=3
  · subst m;exact ceiling (M:=13) (n:=2) (by decide) small (by decide) (by decide +kernel)
  by_cases d : m≤10
  · have eq : cap m=63 := by unfold cap;repeat' first | omega | split
    apply ceiling (M:=48) (n:=2) (by decide) small (by omega)
    rw [eq];decide +kernel
  by_cases l : m≤12
  · have eq : cap m=132 := by unfold cap;repeat' first | omega | split
    apply ceiling (M:=58) (n:=3) (by decide) small (by omega)
    rw [eq];decide +kernel
  have eq : cap m=263 := by unfold cap;repeat' first | omega | split
  apply ceiling (M:=213) (n:=3) (by decide) small (by omega)
  rw [eq];decide +kernel

end ReverseWord
end Classification.Six
