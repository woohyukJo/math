import Classification.Quartic.Data
import Classification.OctalCellAccount

namespace Classification.Octal.Quartic

/-- Partial words charge the entering half-step. Full words resume
    at the last bin with the current credit. -/
structure DataOK : Prop where
  starts : ∀ n<64, startCheck n=true
  blocks : ∀ j<274, fullCheck j=true

/-- Both kinds of word use the envelope of a fixed residue class. -/
def Account (b n x p : Nat) :=
  goal≤p ∨ ∃ y u, x≤y ∧ y<4096 ∧ x%7=y%7 ∧ u≤p ∧ run b n y u=true

variable {b n x y p q j : Nat}

private theorem orderCheck :
    (List.range 274).all (fun t => decide (credit t≤credit (t+1)) &&
      decide (credit t<goal → top t<4096))=true := by decide +kernel

theorem scheduleSpec (hj : j<274) :
    credit j≤credit (j+1) ∧ (credit j<goal → top j<4096) := by
  have g := List.all_eq_true.mp orderCheck j (List.mem_range.mpr hj)
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using g

theorem creditMono (le : x≤y) (hi : y≤274) : credit x≤credit y := by
  induction y with
  | zero => rw [show x=0 by omega];exact Nat.le_refl _
  | succ y ih =>
    by_cases eq : x=y+1
    · rw [eq];exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega) (by omega)) (scheduleSpec hi).1

theorem feeMono (le : x≤y) (hi : y<4096) : fee x≤fee y := by
  unfold fee
  exact creditMono (by omega) (by omega)

theorem freeEntry (hx : x≤28) : fee x=0 := by
  have z : fee 28=0 := by decide +kernel
  have := feeMono hx (by decide)
  omega

theorem activeBin (hx : x<4096) (low : fee x<goal) :
    ∃ j, j<274 ∧ credit j=fee x ∧ credit j≠credit (j+1) ∧
      x≤top j ∧ top j<4096 := by
  have last : credit 274=goal := by decide +kernel
  suffices walk : ∀ n j, j+n=274 → credit j=fee x → x≤top j →
      ∃ t, t<274 ∧ credit t=fee x ∧ credit t≠credit (t+1) ∧
        x≤top t ∧ top t<4096 from
    walk (274-x/15) (x/15) (by omega) rfl (by unfold top;omega)
  intro n
  induction n with
  | zero =>
    intro j lim e _
    rw [show j=274 by omega,last] at e
    omega
  | succ n ih =>
    intro j lim e fit
    by_cases g : credit j=credit (j+1)
    · exact ih (j+1) (by omega) (g.symm.trans e) (by unfold top at fit ⊢;omega)
    exact ⟨j,by omega,e,g,fit,(scheduleSpec (by omega : j<274)).2 (by omega)⟩

theorem finish (g : Account b 0 x p) : goal≤p ∨ fee x≤p := by
  rcases g with h|⟨z,u,le,lim,_,price,check⟩
  · exact .inl h
  rw [run,decide_eq_true_eq] at check
  exact .inr (Nat.le_trans (feeMono le lim) (Nat.le_trans check price))

theorem fullWord (data : DataOK) (hb : b<128) (small : x<4096)
    (mem : q∈[1,2,4]) (eq : (x+b+q)%7=0) (low : fee x<goal) :
    Account b 64 x (fee x) := by
  obtain ⟨j,hj,e,ne,above,lim⟩ := activeBin small low
  have g := data.blocks j hj
  rw [fullCheck,Bool.or_eq_true,beq_iff_eq] at g
  have t := g.resolve_left ne
  simp only [List.all_eq_true,List.mem_range] at t
  have bound : round (top j) b q 64≤top j := Nat.sub_le _ _
  exact .inr ⟨_,_,by unfold round;omega,Nat.lt_of_le_of_lt bound lim,
    by unfold round;omega,Nat.le_of_eq e,t b hb q mem⟩

theorem starting (data : DataOK) (len : n<64) (hb : b<128) (lo : x≤15+Cell.index b n)
    (mem : q∈[1,2,4]) (eq : (x+b+q+6*(64-n))%7=0) (cheap : Cell.index b n<128) :
    Account b n x (half (Cell.index b n)) := by
  have g := data.starts n len
  rw [startCheck,List.all_eq_true] at g
  have t := g b (List.mem_range.mpr hb)
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at t
  have h := t.resolve_left (by omega)
  have bound : round (15+Cell.index b n) b q n≤15+Cell.index b n := Nat.sub_le _ _
  exact .inr ⟨_,_,by unfold round;omega,by omega,by unfold round;omega,
    Nat.le_refl _,h q mem⟩

theorem advance (g : Account b (n+1) x p)
    (bound : y+41≤x+O.s x+Cell.index b n)
    (phase : (y+41)%7=(2*x+Cell.index b n)%7) :
    goal≤p+half (Cell.index b n) ∨
    (y<4096 ∧ Account b n y (p+2*half (Cell.index b n))) := by
  rcases g with paid|⟨z,u,le,lim,eq,price,test⟩
  · exact .inl (by omega)
  have high := Cell.majorant false le lim (fun _ => eq)
  let v := Cell.ceiling false z+Cell.index b n
  have lo : y+41≤v := by unfold v;omega
  by_cases done : goal≤u
  · exact .inl (by omega)
  rw [run,if_neg done] at test
  change (if v<41 then true else if 4137≤v then decide (goal≤u+half (Cell.index b n))
    else run b n (v-41) (u+2*half (Cell.index b n)))=true at test
  rw [if_neg (by omega : ¬v<41)] at test
  by_cases over : 4137≤v
  · rw [if_pos over,decide_eq_true_eq] at test
    exact .inl (by omega)
  rw [if_neg over] at test
  refine .inr ⟨by omega,.inr ⟨v-41,_,by omega,by omega,?_,?_,test⟩⟩
  · have residue := (Cell.shapeSpec lim).2.2.1
    unfold v at *;omega
  omega

end Classification.Octal.Quartic
