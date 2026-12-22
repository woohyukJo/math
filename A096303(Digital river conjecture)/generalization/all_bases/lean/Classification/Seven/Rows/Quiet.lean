import Classification.Seven.Rows.Defs

namespace Classification.Seven.Rows
open Clock

variable {h c i : Nat} {v : Nat → Int}

theorem afterReset (g : Flow h c v) (time : i<7^h) (hit : Repeat h c i (v i)) :
    (v (i+1)).toNat≤10*h := by
  obtain ⟨pos,small⟩ := g.reset time hit
  have := g.coeff
  have := g.big
  have big : 300*(h/6)+600<7^(h/6) := Reverse.growth R _ (by omega)
  have digits : R.s (current h c i (v i)).toNat≤6*(h/6) :=
    R.lowDigits (h/6) _ (by change _<7^(h/6);omega)
  rw [g.tick i time,trial,if_pos pos]
  omega

/-- Trace the final nonnegative segment. A reset or a negative input
    starts a new segment within the same small allowance. -/
private theorem segment {j : Nat} (g : Flow h c v) (time : j≤7^h)
    (lo : i≤j) (small : (v i).toNat≤10*h) (pos : 0≤v j) :
    ∃ t x, i≤t ∧ x≤10*h ∧ Tagged c 0 t x ∧ Track c 0 t x j (v j).toNat := by
  induction j with
  | zero =>
    rw [show i=0 by omega] at small
    exact ⟨0,_,lo,small,(g.code 0 time).tag pos,.start⟩
  | succ j ih =>
    by_cases fresh : (v (j+1)).toNat≤10*h
    · exact ⟨j+1,_,lo,fresh,(g.code _ time).tag pos,.start⟩
    have prior : i≤j := by
      by_cases eq : i=j+1
      · rw [eq] at small;omega
      omega
    have no : ¬ Repeat h c j (v j) := fun r => fresh (afterReset g time r)
    have step := g.plain time no
    have old : 0≤v j := by
      by_cases neg : ¬0≤v j
      · have := g.coeff
        have := g.big
        rw [trial,if_neg neg] at step
        change v (j+1)=v j+(6*h:Nat)+c-R.s (-1-v j).toNat-R.s (j+1) at step
        omega
      omega
    rw [trial,if_pos old] at step
    obtain ⟨t,x,b,l,tag,path⟩ := ih (by omega) prior old
    refine ⟨t,x,b,l,tag,.step path (by omega) ?_⟩
    have := residue (v j).toNat
    have := residue j
    unfold Seven.phase;omega

private theorem prefixCost {t : Nat} (lo : (c-1)*7^5+1≤t) (hi : t<7^6) :
    c≤R.s t := by
  have e : R.s t=R.s (t/7^5)+R.s (t%7^5) := R.splitDigit t 5
  rw [R.small (t/7^5) (by change _<7;omega)] at e
  by_cases high : c≤t/7^5
  · omega
  have := R.s_pos (t%7^5) (by omega)
  omega

theorem quiet (g : Flow h c v) (time : i≤7^h)
    (late : (c-1)*7^(h-1)+7^(h-6)≤i) (small : (v i).toNat≤10*h) :
    (v (7^h)).toNat<7^(h-5) := by
  by_cases pos : 0≤v (7^h)
  · obtain ⟨t,x,lo,low,tag,path⟩ := segment g (Nat.le_refl _) time small pos
    have := g.big
    have := g.coeff
    let q := (c-1)*7^5+1
    have start : q*7^(h-6)≤t := by
      unfold q
      rw [Nat.succ_mul,Nat.mul_assoc (c-1),← Nat.pow_add,show 5+(h-6)=h-1 by omega]
      omega
    have len : h-(h-6)=6 := by omega
    have fit := heightFit (h/10)
    have w := Seven.suffix (n:=h-6) (m:=h) (B:=0) (c:=c) (d:=0) (q:=q)
      (by omega) (by omega) (by rw [len];unfold q;omega) (by intro;omega)
      (by
        intro u a b
        rw [len] at b
        rw [R.s_zero]
        have := prefixCost (c:=c) a b;omega)
      (longFloor (by omega : 2≤h/10) (by omega : 2*height (h/10)+1≤h-6))
    have big : 300*(h/10)+600<7^(h/10) := Reverse.growth R _ (by omega)
    have stop : 7^h=q*7^(h-6)+(7^h-q*7^(h-6)) :=
      (Nat.add_sub_of_le (Nat.le_trans start path.time)).symm
    have bound := (w start (Nat.le_of_eq stop) (by omega) tag path).2 stop
    have : 7^(h/10)<7^(h-5) := R.powStrict (by omega : h/10<h-5)
    omega
  have : 0<7^(h-5) := R.pow_pos _
  omega

end Classification.Seven.Rows
