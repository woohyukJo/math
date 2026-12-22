import Classification.Six.Half.Lift
import Classification.Six.After

namespace Classification.Six.Half
open One (Mark)

/-- Follow the local height until it reaches the line or dips below
    zero. In the latter case r is the complement of the negative
    output, and the final test guarantees recovery on the next step. -/
private def check (a : Nat) : Nat → Nat → Nat → Bool
  | 0,j,v => decide (j+1≤v+a)
  | n+1,j,v =>
    if j+1≤v+a then true
    else if dig j≤v+dig v+a then check a n (j+1) (v+dig v+a-dig j)
    else
      let r := dig j-(v+dig v+a)-1
      decide (j+2≤12 ∧ r<36 ∧ r+1+dig r+dig (j+1)+(j+3)≤20+a)

private theorem lagInputs {a j v : Nat} (mode : a=1 ∨ a=2) (time : j≤6)
    (lag : v+a<j+1) (tag : Mark a j v) : check a (12-j) j v=true := by
  have table : ∀ a : Fin 3, ∀ j v : Fin 7,
      (a.val=1 ∨ a.val=2) → v.val+a.val<j.val+1 →
      phase a.val 0 j.val v.val=One.code (36-j.val%36) →
      check a.val (12-j.val) j.val v.val=true := by decide +kernel
  exact table ⟨a,by omega⟩ ⟨j,by omega⟩ ⟨v,by omega⟩ mode lag tag

private theorem checkedPath {c a I X j v n : Nat} (clock : 36 ∣ I) (space : 36 ∣ X)
    (pos : 0<X) (balance : c+R.s X=a+R.s I) (gain : R.s I+20≤R.s (X-1)+c)
    (time : j+n≤12) (test : check a n j v=true) :
    ∃ t w, t≤12 ∧ t+1≤w+a ∧ Path c (I+j) (X+v) (I+t) (X+w) := by
  induction n generalizing j v with
  | zero =>
    rw [check,decide_eq_true_eq] at test
    exact ⟨j,v,by omega,test,.refl _ _⟩
  | succ n ih =>
    by_cases ready : j+1≤v+a
    · exact ⟨j,v,by omega,ready,.refl _ _⟩
    have clk := rightDigits (m:=2) clock (by omega : j<6^2)
    have loc := rightDigits (m:=2) space (by omega : v<6^2)
    rw [digEq j (by omega)] at clk
    rw [digEq v (by omega)] at loc
    rw [check,if_neg ready] at test
    split at test
    next ok =>
      obtain ⟨t,w,lim,high,p⟩ := ih (by omega) test
      exact ⟨t,w,lim,high,.step (by omega) p⟩
    next below =>
      let r := dig j-(v+dig v+a)-1
      change decide (j+2≤12 ∧ r<36 ∧ r+1+dig r+dig (j+1)+(j+3)≤20+a)=true at test
      obtain ⟨lim,small,budget⟩ := of_decide_eq_true test
      have size := Nat.le_of_dvd pos space
      have jump : X-1-r+R.s (I+j)=X+v+R.s (X+v)+c := by unfold r at *;omega
      have old := leftDigits (m:=2) space pos small
      have next := rightDigits (m:=2) clock (by omega : j+1<6^2)
      rw [← digEq r (by omega),← digEq (j+1) (by omega)] at budget
      let w := R.s (X-1)+c-(R.s I+r+1+R.s r+R.s (j+1))
      have repair : X+w+R.s (I+(j+1))=X-1-r+R.s (X-1-r)+c := by unfold w;omega
      exact ⟨j+2,w,lim,by unfold w;omega,.step jump (.step repair (.refl _ _))⟩

theorem checkpoint {c a I X j v : Nat} (mode : a=1 ∨ a=2) (div : 4 ∣ I)
    (clock : 36 ∣ I) (space : 36 ∣ X) (pos : 0<X) (balance : c+R.s X=a+R.s I)
    (gain : R.s I+20≤R.s (X-1)+c) (time : j≤6) (tag : Mark c (I+j) (X+v)) :
    ∃ t w, t≤12 ∧ t+1≤w+a ∧ Path c (I+j) (X+v) (I+t) (X+w) := by
  by_cases ready : j+1≤v+a
  · exact ⟨j,v,by omega,ready,.refl _ _⟩
  exact checkedPath clock space pos balance gain (by omega)
    (lagInputs mode time (by omega) (mark div balance tag))

end Classification.Six.Half
