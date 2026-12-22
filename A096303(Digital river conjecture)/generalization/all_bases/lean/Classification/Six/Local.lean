import Classification.Six.Defs

namespace Classification.Six
set_option Elab.async false

private def sum (x : Nat) := x%6+x/6

private theorem digit {x : Nat} (small : x<36) : R.s x=sum x := by
  have e : R.s x=R.s (x/6)+x%6 := R.s_div _
  rw [e,R.small (x/6) (by change _<6;omega),sum,Nat.add_comm]

/-- Each recursive call advances one step, or two if a dip occurs.
    At m=0 dips are forbidden. At m=10 each dip must clear the target
    in its next step, so the same test works for all larger m. -/
private def trial (c m : Nat) : Nat → Nat → Nat → Bool
  | 0,_,x => decide (36≤x)
  | n+1,i,x =>
    if 36≤x then true
    else decide (i<36) &&
      (if sum i≤x+sum x+c then trial c m n (i+1) (x+sum x+c-sum i)
       else
         let r := sum i-(x+sum x+c)-1
         let cost := r+sum r+sum (i+1)+2
         decide (2≤m) && decide (i+2≤36) && decide (r<36) &&
         decide (cost≤5*m+c) &&
         (if m=10 then decide (36+cost≤5*m+c)
          else trial c m n (i+2) (5*m+c-cost)))

private instance {a c d i x : Nat} : Decidable (Tagged a c d i x) := by
  unfold Tagged
  infer_instance

private def rows (a c m : Nat) :=
  (List.range (if m=0 then 36 else 7)).all fun i =>
    (List.range 36).all fun x =>
      !(decide (Tagged a c 0 i x) && decide (m≠0 ∨ i+1≤x+c)) || trial c m 36 i x

private def tests (a c : Nat) :=
  rows a c 0 && (List.range' 8 3).all (fun m => rows a c m)

set_option maxHeartbeats 6000000 in
private theorem checked : tests 1 1=true ∧ tests 1 2=true ∧ tests 2 2=true ∧ tests 2 3=true := by
  decide +kernel

variable {a c C m i x n : Nat}

private theorem tested (mode : Mode a c) (ord : m=0 ∨ (8≤m ∧ m≤10))
    (tag : Tagged a c 0 i x) (time : i<(if m=0 then 36 else 7))
    (small : x<36) (ok : m≠0 ∨ i+1≤x+c) :
    trial c m 36 i x=true := by
  have suite : tests a c=true := by
    rcases mode with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
    · exact checked.1
    · exact checked.2.1
    · exact checked.2.2.1
    exact checked.2.2.2
  rw [tests,Bool.and_eq_true,List.all_eq_true] at suite
  have h : rows a c m=true := by
    rcases ord with rfl|bounds
    · exact suite.1
    exact suite.2 m (List.mem_range'_1.mpr (by omega))
  simp only [rows,List.all_eq_true,List.mem_range] at h
  have g := h i time x small
  rw [decide_eq_true tag,decide_eq_true ok] at g
  exact g

private theorem above (div : 36 ∣ C) (small : x<36) :
    R.s (C+x)=R.s C+R.s x := by
  obtain ⟨q,h⟩ := div
  have eq : R.s (q*36+0)=R.s q+R.s 0 := R.prefixSum q 2 0 (by decide)
  rw [Nat.add_zero,R.s_zero,Nat.add_zero] at eq
  rw [h,Nat.mul_comm 36 q,eq]
  exact R.prefixSum q 2 x small

private theorem belowBound (bd : Boundary C m) (div : 36 ∣ C) (small : x<36) :
    R.s (C-1-x)+R.s x+1=R.s C+5*m := by
  obtain ⟨q,h⟩ := div
  have pos := bd.pos
  have below (v : Nat) (hv : v<36) : R.s (C-1-v)+R.s v=R.s (q-1)+10 := by
    have t : R.s (35-v)+R.s v=10 := R.complement 2 v hv
    have u : R.s ((q-1)*36+(35-v))=R.s (q-1)+R.s (35-v) :=
      R.prefixSum _ 2 _ (by change _<36;omega)
    rw [show C-1-v=(q-1)*36+(35-v) by omega,u,Nat.add_assoc,t]
  have b := below 0 (by decide)
  rw [Nat.sub_zero,R.s_zero,Nat.add_zero] at b
  have := below x small
  have := bd.drop
  omega

private theorem sound (align : 36 ∣ C)
    (bd : 2≤m → ∃ M, Boundary C M ∧ (M=m ∨ m=10 ∧ 10≤M))
    (time : i≤36) (g : trial c m n i x=true) : Reaches36 c C i x := by
  induction n generalizing i x with
  | zero =>
    rw [trial,decide_eq_true_eq] at g
    exact ⟨_,_,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases top : 36≤x
    · exact ⟨_,_,by omega,by omega,.refl _ _⟩
    rw [trial,if_neg top,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨ht,check⟩ := g
    have hx : x<36 := by omega
    have clock := above align ht
    have value := above align hx
    rw [digit ht] at clock
    rw [digit hx] at value
    split at check
    next pos =>
      obtain ⟨j,y,h,b,path⟩ := ih (by omega) check
      exact ⟨j,y,h,b,.step (by omega) path⟩
    next neg =>
      let r := sum i-(x+sum x+c)-1
      let cost := r+sum r+sum (i+1)+2
      change (decide (2≤m) && decide (i+2≤36) && decide (r<36) &&
        decide (cost≤5*m+c) && (if m=10 then decide (36+cost≤5*m+c)
          else trial c m n (i+2) (5*m+c-cost)))=true at check
      simp only [Bool.and_eq_true,decide_eq_true_eq] at check
      obtain ⟨⟨⟨⟨hm,t⟩,hr⟩,pay⟩,later⟩ := check
      obtain ⟨M,b,matchM⟩ := bd hm
      have room := Nat.le_of_dvd b.pos align
      have below := belowBound b align hr
      rw [digit hr] at below
      have clk := above align (by omega : i+1<36)
      rw [digit (by omega : i+1<36)] at clk
      have tail : Reaches36 c C (i+2) (5*M+c-cost) := by
        split at later
        next last =>
          rw [decide_eq_true_eq] at later
          exact ⟨_,_,by omega,by omega,.refl _ _⟩
        next small =>
          rw [show M=m by omega]
          exact ih t later
      obtain ⟨j,y,h,b,path⟩ := tail
      refine ⟨j,y,h,b,.step (y:=C-1-r) ?_ (.step ?_ path)⟩
      · unfold r;omega
      rw [Nat.add_assoc C i 1]
      unfold cost at *;omega

theorem start36 {a c C i x : Nat} (mode : Mode a c) (div : 36 ∣ C)
    (tag : Tagged a c 0 i x) (lt : i<36) (low : i+1≤x+c) : Reaches36 c C i x := by
  by_cases top : 36≤x
  · exact ⟨_,_,by omega,by omega,.refl _ _⟩
  exact sound div (by intro;omega) (by omega)
    (tested mode (m:=0) (.inl rfl) tag lt (by omega) (.inr low))

theorem return36 {a c C m i x : Nat} (mode : Mode a c) (bd : Boundary C m)
    (big : 8≤m) (tag : Tagged a c 0 i x) (time : i≤6) : Reaches36 c C i x := by
  by_cases top : 36≤x
  · exact ⟨_,_,by omega,by omega,.refl _ _⟩
  have align : 36 ∣ C := Nat.dvd_trans (Nat.pow_dvd_pow 6 bd.order) bd.align
  have g := tested mode (m:=min m 10) (by omega) tag (by split <;> omega) (by omega)
    (.inl (by omega))
  exact sound align (fun _ => ⟨m,bd,by omega⟩) (by omega) g

end Classification.Six
