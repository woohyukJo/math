import Classification.Cubic.Data
import Classification.OctalCellAccount

namespace Classification.Octal.Cubic

/-- The two tables certify partial and full 512-clock words. -/
structure DataOK : Prop where
  starts : ∀ n<512, startCheck n=true
  blocks : ∀ j<32, fullCheck j=true

/-- A tight certificate follows the actual height. The other option
    permits a larger height with the same residue. -/
def Account (b n x p : Nat) :=
  goal≤p ∨ ∃ tight z u, x≤z ∧ z<4096 ∧ x%7=z%7 ∧ (tight=true → x=z) ∧
    u≤p ∧ run tight b n z u=true

variable {b n x y z p q j : Nat}

private theorem orderCheck :
    (List.range 31).all (fun t => decide (credit t≤credit (t+1)))=true := by decide +kernel

theorem creditMono (le : x≤y) (hi : y<32) : credit x≤credit y := by
  induction y with
  | zero => rw [show x=0 by omega];exact Nat.le_refl _
  | succ y ih =>
    by_cases eq : x=y+1
    · rw [eq];exact Nat.le_refl _
    have order := List.all_eq_true.mp orderCheck y (List.mem_range.mpr (by omega))
    exact Nat.le_trans (ih (by omega) (by omega)) (of_decide_eq_true order)

theorem feeMono (le : x≤y) (hi : y<4096) : fee x≤fee y := by
  unfold fee
  exact creditMono (by omega) (by omega)

theorem freeEntry (hx : x≤28) : fee x=0 := by
  have z : fee 28=0 := by decide +kernel
  have := feeMono hx (by decide)
  omega

theorem finish (g : Account b 0 x p) : goal≤p ∨ fee x≤p := by
  rcases g with h|⟨tight,z,u,le,lim,_,_,price,test⟩
  · exact .inl h
  rw [run,decide_eq_true_eq] at test
  exact .inr (Nat.le_trans (feeMono le lim) (Nat.le_trans test price))

/-- If the envelope fails, the exact alternatives cover each possible
    member of the residue class in a slice of width at most 128. -/
private theorem checked (le : x≤z) (lim : z<4096) (same : x%7=z%7)
    (width : z≤x+127) (g : check b n z p=true) : Account b n x p := by
  rw [check,Bool.or_eq_true,List.all_eq_true] at g
  rcases g with upper|exactRuns
  · exact .inr ⟨false,z,p,le,lim,same,by intro h;contradiction,Nat.le_refl _,upper⟩
  let t := (z-x)/7
  have eq : z-7*t=x := by unfold t;omega
  have h := exactRuns t (List.mem_range.mpr (by unfold t;omega))
  rw [Bool.or_eq_true,decide_eq_true_eq,eq] at h
  exact .inr ⟨true,x,p,Nat.le_refl _,by omega,rfl,fun _ => rfl,Nat.le_refl _,
    h.resolve_left (by unfold t;omega)⟩

theorem fullWord (data : DataOK) (hb : b<94) (small : x<4096)
    (mem : q∈[3,5,6]) (eq : (x+b+q)%7=0) (low : fee x<goal) :
    Account b 512 x (fee x) := by
  have g := data.blocks (x/128) (by omega)
  rw [fullCheck,Bool.or_eq_true,beq_iff_eq] at g
  unfold fee at low
  have t := g.resolve_left (by omega)
  simp only [List.all_eq_true,List.mem_range] at t
  apply checked _ _ _ _ (t b hb q mem)
  all_goals unfold round top;omega

theorem starting (data : DataOK) (len : n<512) (hb : b<94) (lo : x≤8+index b n)
    (mem : q∈[3,5,6]) (eq : (x+b+q+6*(512-n))%7=0) (cheap : index b n<94) :
    Account b n x (half (index b n)) := by
  have g := data.starts n len
  rw [startCheck,List.all_eq_true] at g
  have t := g b (List.mem_range.mpr hb)
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at t
  have h := t.resolve_left (by omega)
  apply checked _ _ _ _ (h q mem)
  all_goals unfold round;omega

theorem advance (g : Account b (n+1) x p)
    (bound : y+48=x+O.s x+index b n)
    (phase : (y+48)%7=(2*x+index b n)%7) :
    goal≤p+half (index b n) ∨
    (y<4096 ∧ Account b n y (p+2*half (index b n))) := by
  rcases g with paid|⟨tight,z,u,le,lim,same,actual,price,test⟩
  · exact .inl (by omega)
  let v := (if tight then z+dig z else Cell.ceiling false z)+index b n
  have exactStep (h : tight=true) : v=y+48 := by
    unfold v
    rw [if_pos h,← digEq z (by omega),← actual h,bound]
  have lo : y+48≤v := by
    by_cases h : tight=true
    · exact Nat.le_of_eq (exactStep h).symm
    have high := Cell.majorant false le lim (fun _ => same)
    unfold v;rw [if_neg h];omega
  by_cases done : goal≤u
  · exact .inl (by omega)
  rw [run,if_neg done] at test
  change (if v<48 then true else if 4144≤v then decide (goal≤u+half (index b n))
    else run tight b n (v-48) (u+2*half (index b n)))=true at test
  rw [if_neg (by omega : ¬v<48)] at test
  by_cases over : 4144≤v
  · rw [if_pos over,decide_eq_true_eq] at test
    exact .inl (by omega)
  rw [if_neg over] at test
  refine .inr ⟨by omega,.inr ⟨tight,v-48,_,by omega,by omega,?_,?_,?_,test⟩⟩
  · by_cases h : tight=true
    · rw [exactStep h];omega
    have residue := (Cell.shapeSpec lim).2.2.1
    unfold v at *;rw [if_neg h] at lo ⊢;omega
  · intro h;rw [exactStep h];omega
  omega

end Classification.Octal.Cubic
