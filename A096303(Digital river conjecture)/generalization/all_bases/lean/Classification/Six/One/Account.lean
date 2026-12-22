import Classification.Six.One.Data
import Classification.Six.Defs

namespace Classification.Six.One
open Cell (half index)
set_option Elab.async false

structure DataOK : Prop where
  starts : ∀ n<36, startCheck n=true
  blocks : ∀ j<1296, fullCheck j=true

/-- The accumulated cost reaches the target or passes the exact
    trajectory test for the remaining steps. -/
def Account (b n x p : Nat) := target≤p ∨ run b n x p=true

variable {b n x y p q : Nat}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem digitCheck :
    (List.range 1296).all (fun t => digit t==dig t)=true := by decide +kernel

theorem digitSpec (small : x<1296) : R.s x=digit x := by
  have g := List.all_eq_true.mp digitCheck x (List.mem_range.mpr small)
  rw [beq_iff_eq] at g
  rw [digEq x (by omega),g]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem orderCheck :
    (List.range 1295).all (fun t => decide (toll t≤toll (t+1)))=true := by decide +kernel

theorem feeMono (le : x≤y) (hi : y<1296) : toll x≤toll y := by
  induction y with
  | zero => rw [show x=0 by omega];exact Nat.le_refl _
  | succ y ih =>
    by_cases eq : x=y+1
    · rw [eq];exact Nat.le_refl _
    have g := List.all_eq_true.mp orderCheck y (List.mem_range.mpr (by omega))
    exact Nat.le_trans (ih (by omega) (by omega)) (of_decide_eq_true g)

theorem freeEntry (hx : x≤4) : toll x=0 := by
  have z : toll 4=0 := by decide +kernel
  have := feeMono hx (by decide)
  omega

theorem finish (g : Account b 0 x p) : target≤p ∨ toll x≤p := by
  simpa only [Account,run,decide_eq_true_eq] using g

theorem fullWord (data : DataOK) (hb : b<69) (small : x<1296)
    (mem : q=code 36) (eq : (x+b+q+4)%5=0) (low : toll x<target) :
    Account b 36 x (toll x) := by
  have g := data.blocks x small
  rw [fullCheck,List.all_eq_true] at g
  have check := g b (List.mem_range.mpr hb)
  rw [mem] at eq
  rw [Bool.or_eq_true,decide_eq_true_eq] at check
  rw [Account,or_iff_right (Nat.not_le_of_gt low)]
  exact check.resolve_left (fun h => h eq)

theorem starting (data : DataOK) (len : n<36) (hb : b<69) (lo : x+5≤index b n)
    (mem : q=code n) (eq : (x+b+q+4*(36-n)+4)%5=0) (cheap : index b n<69) :
    Account b n x (half (index b n)) := by
  have g := data.starts n len
  rw [startCheck,List.all_eq_true] at g
  have check := g b (List.mem_range.mpr hb)
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at check
  have h := check.resolve_left (by omega)
  rw [mem] at eq
  exact .inr ((h x (by omega)).resolve_left (fun f => f eq))

theorem advance (g : Account b (n+1) x p) (small : x<1296)
    (bound : y+45=x+R.s x+index b n) :
    target≤p+half (index b n) ∨
    (y<1296 ∧ Account b n y (p+2*half (index b n))) := by
  rcases g with paid|test
  · exact .inl (by omega)
  by_cases done : target≤p
  · exact .inl (by omega)
  rw [digitSpec small] at bound
  rw [run,if_neg done] at test
  change (if x+digit x+index b n<45 then true else
    if 1341≤x+digit x+index b n then decide (target≤p+half (index b n))
    else run b n (x+digit x+index b n-45) (p+2*half (index b n)))=true at test
  rw [← bound,if_neg (by omega : ¬y+45<45),Nat.add_sub_cancel] at test
  by_cases over : 1341≤y+45
  · rw [if_pos over,decide_eq_true_eq] at test
    exact .inl test
  rw [if_neg over] at test
  exact .inr ⟨by omega,.inr test⟩

end Classification.Six.One
