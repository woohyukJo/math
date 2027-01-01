import Classification.General.PreLawCouple

/-! Every fixed finite string of low digits has the product law on long intervals, uniformly in the location of the interval. -/
namespace Classification.General.PreNearby

variable {b m n e B k s U H i j N M : Nat} {A : Int} {f g h : Nat → Int}

theorem cube.last (B n : Nat) (F : List Nat → Int) :
    cube B n (fun xs => total (fun y => F (xs++[y])) B) = cube B (n+1) F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [cube,cube]
    exact total.congr (fun i _ => ih (fun xs => F (i::xs)))

theorem all_shifts (hb : 2 ≤ b) (law : Flat b A s n) (e : Nat)
    (F : List Nat → Int) (lim : ∀ xs, (F xs).natAbs ≤ M) :
    ∀ k, Close (probe b (b^e) A s n F 0) (probe b (b^e) A s n F k) := by
  let f := probe b (b^e) A s n F
  have step (k : Nat) : Close (f (k+(b-1))) (f k) := by
    by_cases empty : n=0
    · subst n
      refine Close.couple (H:=b-1) (N:=0) (M:=M)
        (fun _ => lim _) (fun _ => lim _) ?_
      intro x _
      simp only [f,probe,sample,endAt]
      rw [show x+(k+(b-1))=x+(b-1)+k by omega]
    exact bias hb law (by omega) e F lim k
  have iterate (k r : Nat) : Close (f (k+(b-1)*r)) (f k) := by
    induction r with
    | zero => rw [Nat.mul_zero,Nat.add_zero];exact Close.same (by intro;rfl)
    | succ r ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact (step _).trans ih
  have divisible : (b-1) ∣ b^e-1 := by
    clear iterate step f
    induction e with
    | zero => simp
    | succ e ih =>
      have pos := Nat.pow_pos (n:=e) (by omega : 0 < b)
      have enough := Nat.le_mul_of_pos_right (b^e) (by omega : 0 < b)
      rw [Nat.pow_succ,show b^e*b-1=b^e*(b-1)+(b^e-1) by rw [Nat.mul_sub,Nat.mul_one];omega]
      exact Nat.dvd_add (Nat.dvd_mul_left _ _) ih
  intro k
  induction k with
  | zero => exact Close.same (by intro;rfl)
  | succ k ih =>
    obtain ⟨r,eq⟩ := divisible
    have link : f k = f (k+1+(b-1)*r) := by
      have := Nat.pow_pos (n:=e) (by omega : 0 < b)
      rw [show k+1+(b-1)*r=k+b^e by omega]
      funext x
      simp only [f,probe,← Nat.add_assoc,Nat.add_mod_right]
    exact ih.trans (show Close (f k) (f (k+1)) by rw [link];exact iterate _ _)

theorem flat (hb : 2 ≤ b) (A : Int) (s n : Nat) : Flat b A s n := by
  induction n with
  | zero =>
    intro e F M _ zero
    change F [] = 0 at zero
    simp only [sample,zero]
    intro k
    exact ⟨0,by intros;simp [mass,total.const]⟩
  | succ n ih =>
    intro e F M lim zero
    let B := b^e
    let g := probe b B A s n F
    let test := fun xs : List Nat => total (fun y => F (xs++[y])) B
    have bound (xs) : (test xs).natAbs ≤ B*M := by
      have ok := mass.bound (f:=fun y => F (xs++[y])) (fun i => lim _) 0 B
      simpa only [mass,Nat.zero_add] using ok
    have remaining := ih e test _ bound ((cube.last B n F).trans zero)
    have error := Tiny.sum (n:=B) (fun i x => g 0 x-g i x)
      (fun i _ => all_shifts hb ih e F lim i)
    apply Tiny.cancel B (Nat.pow_pos (by omega))
    apply (error.add remaining).eq
    intro v
    dsimp only
    rw [total.sub,total.const,samples]
    have first : g 0 v = F (sample b B A n s v ++ [endAt b A n s v%B]) := rfl
    have cycle : total (fun i => g i v) B = test (sample b B A n s v) := by
      have pos : 0 < B := Nat.pow_pos (by omega)
      have cyc := total.cyclic (fun y => F (sample b B A n s v++[y]))
        (Nat.le_of_lt (Nat.mod_lt (endAt b A n s v) pos))
      refine Eq.trans (total.congr ?_) cyc
      intro i _
      unfold g probe
      rw [Nat.add_mod_mod,Nat.add_comm i]
    rw [cycle,first,Int.sub_add_cancel]

end Classification.General.PreNearby
