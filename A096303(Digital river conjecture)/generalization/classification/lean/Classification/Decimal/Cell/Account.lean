import Classification.Decimal.Cell.Data
import Classification.Decimal.Scale

namespace Classification.Decimal.Cell
set_option Elab.async false

private def shape (x : Nat) :=
  decide (x+dig x≤ceiling x) &&
  decide (ceiling x%9=2*x%9) &&
  decide (9≤x → ceiling (x-9)≤ceiling x)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem shapeAll :
    (List.range 20).all (fun j => (List.range 500).all fun i => shape (500*j+i))=true :=
  by decide +kernel

theorem shapeSpec {x : Nat} (hx : x<10000) :
    x+D.s x≤ceiling x ∧ ceiling x%9=2*x%9 ∧ (9≤x → ceiling (x-9)≤ceiling x) := by
  have h := List.all_eq_true.mp shapeAll (x/500) (List.mem_range.mpr (by omega))
  have g := List.all_eq_true.mp h (x%500) (List.mem_range.mpr (by omega))
  rw [Nat.div_add_mod] at g
  simp only [shape,Bool.and_eq_true,decide_eq_true_eq] at g
  rw [digEq x (by omega)]
  exact ⟨g.1.1,g.1.2,g.2⟩

theorem ceilingPhase {x : Nat} (hx : x<10000) : ceiling x%9=2*x%9 :=
  (shapeSpec hx).2.1

theorem majorant {x y : Nat} (le : x≤y) (lim : y<10000) (eq : x%9=y%9) :
    x+D.s x≤ceiling y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases e : x=y
    · subst y;exact (shapeSpec lim).1
    exact Nat.le_trans (ih (y-9) (by omega) (by omega) (by omega) (by omega))
      ((shapeSpec lim).2.2 (by omega))

/-- Partial words charge the entering half-step. Full words resume
    at the last bin with the current credit. -/
structure DataOK : Prop where
  starts : ∀ n<100, startCheck n=true
  blocks : ∀ j<416, fullCheck j=true

/-- Both kinds of word use the envelope of a fixed residue class. -/
def Account (b n x p : Nat) :=
  goal≤p ∨ ∃ y u, x≤y ∧ y<10000 ∧ x%9=y%9 ∧ u≤p ∧ run b n y u=true

variable {b n x y p q j : Nat}

private theorem orderCheck :
    (List.range 416).all (fun t => decide (credit t≤credit (t+1)) &&
      decide (credit t<goal → top t<10000))=true := by decide +kernel

theorem scheduleSpec (hj : j<416) :
    credit j≤credit (j+1) ∧ (credit j<goal → top j<10000) := by
  have g := List.all_eq_true.mp orderCheck j (List.mem_range.mpr hj)
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using g

theorem creditMono (le : x≤y) (hi : y≤416) : credit x≤credit y := by
  induction y with
  | zero => rw [show x=0 by omega];exact Nat.le_refl _
  | succ y ih =>
    by_cases eq : x=y+1
    · rw [eq];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega) (by omega)) (scheduleSpec hi).1

theorem feeMono (le : x≤y) (hi : y<10000) : fee x≤fee y := by
  unfold fee
  exact creditMono (by omega) (by omega)

theorem freeEntry (hx : x≤36) : fee x=0 := by
  have z : fee 36=0 := by decide +kernel
  have := feeMono hx (by decide)
  omega

theorem activeBin (hx : x<10000) (low : fee x<goal) :
    ∃ j, j<416 ∧ credit j=fee x ∧ credit j≠credit (j+1) ∧
      x≤top j ∧ top j<10000 := by
  have last : credit 416=goal := by decide +kernel
  suffices walk : ∀ n j, j+n=416 → credit j=fee x → x≤top j →
      ∃ t, t<416 ∧ credit t=fee x ∧ credit t≠credit (t+1) ∧
        x≤top t ∧ top t<10000 from
    walk (416-x/24) (x/24) (by omega) rfl (by unfold top;omega)
  intro n
  induction n with
  | zero =>
    intro j lim e _
    rw [show j=416 by omega,last] at e
    omega
  | succ n ih =>
    intro j lim e fit
    by_cases g : credit j=credit (j+1)
    · exact ih (j+1) (by omega) (g.symm.trans e) (by unfold top at fit ⊢;omega)
    exact ⟨j,by omega,e,g,fit,(scheduleSpec (by omega : j<416)).2 (by omega)⟩

theorem finish (g : Account b 0 x p) : goal≤p ∨ fee x≤p := by
  rcases g with h|⟨z,u,le,lim,_,price,check⟩
  · exact .inl h
  rw [run,decide_eq_true_eq] at check
  exact .inr (Nat.le_trans (feeMono le lim) (Nat.le_trans check price))

theorem fullWord (data : DataOK) (hb : b<104) (small : x<10000)
    (mem : q∈phases) (eq : (x+b+q)%9=0) (low : fee x<goal) :
    Account b 100 x (fee x) := by
  obtain ⟨j,hj,e,ne,above,lim⟩ := activeBin small low
  have g := data.blocks j hj
  rw [fullCheck,Bool.or_eq_true,beq_iff_eq] at g
  have t := g.resolve_left ne
  simp only [List.all_eq_true,List.mem_range] at t
  have bound : round (top j) b q 100≤top j := Nat.sub_le _ _
  exact .inr ⟨_,_,by unfold round;omega,Nat.lt_of_le_of_lt bound lim,
    by unfold round;omega,Nat.le_of_eq e,t b hb q mem⟩

theorem starting (data : DataOK) (len : n<100) (hb : b<104) (lo : x≤19+index b n)
    (mem : q∈phases) (eq : (x+b+q+8*(100-n))%9=0) (cheap : index b n<104) :
    Account b n x (half (index b n)) := by
  have g := data.starts n len
  rw [startCheck,List.all_eq_true] at g
  have t := g b (List.mem_range.mpr hb)
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at t
  have h := t.resolve_left (by omega)
  have bound : round (19+index b n) b q n≤19+index b n := Nat.sub_le _ _
  exact .inr ⟨_,_,by unfold round;omega,by omega,by unfold round;omega,
    Nat.le_refl _,h q mem⟩

theorem advance (g : Account b (n+1) x p)
    (bound : y+53≤x+D.s x+index b n)
    (phase : (y+53)%9=(2*x+index b n)%9) :
    goal≤p+half (index b n) ∨
    (y<10000 ∧ Account b n y (p+2*half (index b n))) := by
  rcases g with paid|⟨z,u,le,lim,eq,price,test⟩
  · exact .inl (by omega)
  have high := majorant le lim eq
  let v := ceiling z+index b n
  have lo : y+53≤v := by unfold v;omega
  by_cases done : goal≤u
  · exact .inl (by omega)
  rw [run,if_neg done] at test
  change (if v<53 then true else if 10053≤v then decide (goal≤u+half (index b n))
    else run b n (v-53) (u+2*half (index b n)))=true at test
  rw [if_neg (by omega : ¬v<53)] at test
  by_cases over : 10053≤v
  · rw [if_pos over,decide_eq_true_eq] at test
    exact .inl (by omega)
  rw [if_neg over] at test
  refine .inr ⟨by omega,.inr ⟨v-53,_,by omega,by omega,?_,?_,test⟩⟩
  · have residue := ceilingPhase lim
    unfold v at *;omega
  omega

end Classification.Decimal.Cell
