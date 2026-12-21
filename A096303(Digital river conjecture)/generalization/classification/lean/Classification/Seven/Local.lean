import Classification.Seven.Defs

namespace Classification.Seven
set_option Elab.async false

private def sum (x : Nat) := x%7+x/7

private theorem digit {x : Nat} (small : x<49) : R.s x=sum x := by
  have e : R.s x=R.s (x/7)+x%7 := R.s_div _
  rw [e,R.small (x/7) (by change _<7;omega),sum,Nat.add_comm]

/-- Each recursive call advances one step, or two if a dip occurs.
    At m=0 dips are forbidden. At m=12 each dip must clear the target
    in its next step, so the same test works for all larger m. -/
private def trial (c m : Nat) : Nat → Nat → Nat → Bool
  | 0,_,x => decide (49≤x)
  | n+1,i,x =>
    if 49≤x then true
    else decide (i<49) &&
      (if sum i≤x+sum x+c then trial c m n (i+1) (x+sum x+c-sum i)
       else
         let r := sum i-(x+sum x+c)-1
         let cost := r+sum r+sum (i+1)+2
         decide (2≤m) && decide (i+2≤49) && decide (r<49) &&
         decide (cost≤6*m+c) &&
         (if m=12 then decide (49+cost≤6*m+c)
          else trial c m n (i+2) (6*m+c-cost)))

private instance {c d i x : Nat} : Decidable (Tagged c d i x) := by
  unfold Tagged
  infer_instance

private def rows (c m : Nat) :=
  (List.range (if m=0 then 49 else 11)).all fun i =>
    (List.range 49).all fun x =>
      !(decide (Tagged c 0 i x) && decide (m≠0 ∨ i+1≤x+c)) || trial c m 49 i x

private def tests (c : Nat) :=
  rows c 0 && (List.range' 6 7).all (fun m => rows c m)

set_option maxHeartbeats 6000000 in
private theorem checked : tests 1=true ∧ tests 2=true := by
  decide +kernel

variable {c C m i x n : Nat}

private theorem tested (mode : Mode c) (ord : m=0 ∨ (6≤m ∧ m≤12))
    (tag : Tagged c 0 i x) (time : i<(if m=0 then 49 else 11))
    (small : x<49) (ok : m≠0 ∨ i+1≤x+c) :
    trial c m 49 i x=true := by
  have suite : tests c=true := by
    rcases mode with rfl|rfl
    · exact checked.1
    exact checked.2
  rw [tests,Bool.and_eq_true,List.all_eq_true] at suite
  have h : rows c m=true := by
    rcases ord with rfl|bounds
    · exact suite.1
    exact suite.2 m (List.mem_range'_1.mpr (by omega))
  simp only [rows,List.all_eq_true,List.mem_range] at h
  have g := h i time x small
  rw [decide_eq_true tag,decide_eq_true ok] at g
  exact g

private theorem above (div : 49 ∣ C) (small : x<49) :
    R.s (C+x)=R.s C+R.s x := by
  obtain ⟨q,h⟩ := div
  have eq : R.s (q*49+0)=R.s q+R.s 0 := R.prefixSum q 2 0 (by decide)
  rw [Nat.add_zero,R.s_zero,Nat.add_zero] at eq
  rw [h,Nat.mul_comm 49 q,eq]
  exact R.prefixSum q 2 x small

private theorem belowBound (bd : Boundary C m) (div : 49 ∣ C) (small : x<49) :
    R.s (C-1-x)+R.s x+1=R.s C+6*m := by
  obtain ⟨q,h⟩ := div
  have pos := bd.pos
  have below (v : Nat) (hv : v<49) : R.s (C-1-v)+R.s v=R.s (q-1)+12 := by
    have t : R.s (48-v)+R.s v=12 := R.complement 2 v hv
    have u : R.s ((q-1)*49+(48-v))=R.s (q-1)+R.s (48-v) :=
      R.prefixSum _ 2 _ (by change _<49;omega)
    rw [show C-1-v=(q-1)*49+(48-v) by omega,u,Nat.add_assoc,t]
  have b := below 0 (by decide)
  rw [Nat.sub_zero,R.s_zero,Nat.add_zero] at b
  have := below x small
  have := bd.drop
  omega

private theorem sound (align : 49 ∣ C)
    (bd : 2≤m → ∃ M, Boundary C M ∧ (M=m ∨ m=12 ∧ 12≤M))
    (time : i≤49) (g : trial c m n i x=true) : Reaches49 c C i x := by
  induction n generalizing i x with
  | zero =>
    rw [trial,decide_eq_true_eq] at g
    exact ⟨_,_,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    by_cases top : 49≤x
    · exact ⟨_,_,by omega,by omega,.refl _ _⟩
    rw [trial,if_neg top,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨ht,check⟩ := g
    have hx : x<49 := by omega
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
      change (decide (2≤m) && decide (i+2≤49) && decide (r<49) &&
        decide (cost≤6*m+c) && (if m=12 then decide (49+cost≤6*m+c)
          else trial c m n (i+2) (6*m+c-cost)))=true at check
      simp only [Bool.and_eq_true,decide_eq_true_eq] at check
      obtain ⟨⟨⟨⟨hm,t⟩,hr⟩,pay⟩,later⟩ := check
      obtain ⟨M,b,matchM⟩ := bd hm
      have room := Nat.le_of_dvd b.pos align
      have below := belowBound b align hr
      rw [digit hr] at below
      have clk := above align (by omega : i+1<49)
      rw [digit (by omega : i+1<49)] at clk
      have tail : Reaches49 c C (i+2) (6*M+c-cost) := by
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

theorem start49 {c C i x : Nat} (mode : Mode c) (div : 49 ∣ C)
    (tag : Tagged c 0 i x) (lt : i<49) (low : i+1≤x+c) : Reaches49 c C i x := by
  by_cases top : 49≤x
  · exact ⟨_,_,by omega,by omega,.refl _ _⟩
  exact sound div (by intro;omega) (by omega)
    (tested mode (m:=0) (.inl rfl) tag lt (by omega) (.inr low))

theorem return49 {c C m i x : Nat} (mode : Mode c) (bd : Boundary C m)
    (big : 6≤m) (tag : Tagged c 0 i x) (time : i≤10) : Reaches49 c C i x := by
  by_cases top : 49≤x
  · exact ⟨_,_,by omega,by omega,.refl _ _⟩
  have align : 49 ∣ C := Nat.dvd_trans (Nat.pow_dvd_pow 7 bd.order) bd.align
  have g := tested mode (m:=min m 12) (by omega) tag (by split <;> omega) (by omega)
    (.inl (by omega))
  exact sound align (fun _ => ⟨m,bd,by omega⟩) (by omega) g

end Classification.Seven
