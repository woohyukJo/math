import PowerFamily.DriftSum
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem deficit :
    2*R.ceiling+10*R.M+D*(40*b+5*D*b) < 10*D*R.M := by
  have l := R.low
  have p := Nat.mul_le_mul_left D l
  have w : 46*D+16 < 3*D*D := by rw [Nat.mul_assoc];omega
  have h := Nat.mul_lt_mul_of_pos_right w R.pos
  unfold ceiling V
  rw [R.Bmul,M,Nat.pow_two,R.base]
  rw [R.base] at h
  generalize D=d at *
  arith

theorem totalDrift (v : Nat → Nat) (hv : v (5*R.M) ≤ R.ceiling)
    (h : ∀ i<5*R.M, v i+D ≤ v (i+1)+1+D*(R.s i/D)) : False := by
  have step (j : Nat) (hj : j≤4) := R.driftGroup v j hj h
  have h0 := step 0 (by decide)
  have h1 := step 1 (by decide)
  have h2 := step 2 (by decide)
  have h3 := step 3 (by decide)
  have h4 := step 4 (by decide)
  have t := R.deficit
  clear step h
  simp only [Nat.reduceAdd,Nat.zero_mul,Nat.one_mul] at *
  generalize D=d at *
  generalize R.M=m at *
  generalize b=r at *
  arith

theorem integralDrop (u x y : Nat) (h : R.EqD y ((x:Int)+1))
    (ub : y+D ≤ x+u+1) :
    y+D ≤ x+1+D*(u/D) := by
  have a := Nat.div_add_mod u D
  have l := Nat.mod_lt u R.dPos

  have eq : R.EqD ((y:Int)+D) (((x+1+D*(u/D)):Nat):Int) := by
    obtain ⟨m,e⟩ := h
    exact ⟨m+1-((u/D:Nat):Int),by rw [Int.mul_sub,Int.mul_add,Int.mul_one];omega⟩
  by_cases t : x+1+D*(u/D)<y+D
  · have := eq.step (by omega)
    omega
  omega

theorem forceReturn {v : Nat → Nat} (start : v (b^4-5*R.M) ≤ R.ceiling)
    (move : ∀ i, b^4-5*R.M ≤ i → i<b^4 →
      R.EqD (v (i+1)) ((v i:Int)+1) ∧
      v (i+1)+R.s i ≤ v i+3*D+1) : False := by
  have large := R.Llarge
  have m := R.Blarge
  apply R.totalDrift (fun j => v (b^4-j)) start
  intro j hj
  let i := b^4-(j+1)
  have e : i+1=b^4-j := by unfold i;omega
  obtain ⟨a,h⟩ := move i (by unfold i;omega) (by unfold i;omega)
  have c := R.complement 4 j (by omega)
  rw [show b^4-1-j=i by unfold i;omega] at c
  change v (b^4-j)+D ≤ v i+1+D*(R.s j/D)
  rw [← e]
  exact R.integralDrop _ _ _ a (by omega)

end PowerFamily.Radix
