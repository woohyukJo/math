import Classification.OctalLower

namespace Classification.Octal.Ascend
variable {a i j x y h I M : Nat}

theorem Path.read (p : Path a i x j y) :
    ∃ v : Nat → Nat, v i=x ∧ v j=y ∧
      ∀ k, i≤k → k<j → Path a i x k (v k) ∧ v (k+1)+O.s k=v k+O.s (v k)+a := by
  induction p with
  | refl i x => exact ⟨fun _ => x,rfl,rfl,by intro;omega⟩
  | @step i x y j z e t ih =>
    obtain ⟨v,start,stop,b⟩ := ih
    have := t.order
    refine ⟨fun k => if k=i then x else v k,by simp,?_,?_⟩
    · dsimp only;rw [if_neg (by omega),stop]
    intro k hi hj
    dsimp only
    rw [if_neg (show k+1≠i by omega)]
    by_cases eq : k=i
    · subst k;rw [if_pos rfl,start];exact ⟨.refl _ _,e⟩
    rw [if_neg eq]
    have u := b k (by omega) hj
    exact ⟨.step e u.1,u.2⟩

/-- The last aligned target is I=P-8192. We need only upper
    information about prefixes that are already legitimate paths. -/
def Upper (h a i x : Nat) :=
  let I := 8^h-8192
  ∀ j y, Path a i x j y → j≤I →
    y<8^h ∧ (I≤y → I≤j+4096) ∧ (j=I → y<I)

theorem nextRetained {f : Nat → Nat} {n : Nat} (ha : 1≤a)
    (room : 12288≤8^h) (target : I=8^h-8192) (align : 8^4 ∣ I)
    (cap : Ceiling 63 4096 105 f) (floor : ∀ t, 63≤f t)
    (clock : j+1+n=I) (small : n<4096)
    (le : I≤y+1+f (n+1)) (lt : y<8^h) :
    ∃ z, z+O.s j=y+O.s y+a ∧ I≤z+1+f n := by
  have t := cap.bound (n+1) small
  have u := cap.bound n (by omega)
  have cost := leftDigits align (by omega) (show n<8^4 by change n<4096;omega)
  rw [show I-1-n=j by omega] at cost
  suffices s : I+O.s j≤y+O.s y+a+1+f n by
    exact ⟨y+O.s y+a-O.s j,by omega,by omega⟩
  by_cases top : I≤y
  · have g := Window.clockSum room (by omega : y-I<8192)
    rw [← target,Nat.add_sub_of_le top] at g
    have d : O.s j≤7*h := O.lowDigits h j (by change j<8^h;omega)
    have := floor n
    omega
  let r := I-1-y
  have low := leftDigits align (by omega) (show r<8^4 by change r<4096;unfold r;omega)
  rw [show I-1-r=y by unfold r;omega] at low
  have := cap.stay n small r (by unfold r;omega)
  unfold r at *;omega

theorem retention (ha : 1≤a) (room : 12288≤8^h) (target : I=8^h-8192)
    (align : 8^4 ∣ I) (up : Upper h a i x)
    (hit : Path a i x j y) (time : j≤I) (high : I≤y) :
    ∃ z, Path a i x I z ∧ z<I ∧ I≤z+106 := by
  unfold Upper at up
  rw [← target] at up
  have short : I≤j+4096 := (up j y hit time).2.1 high
  have check := groups.1
  rw [group,Bool.and_eq_true] at check
  have rev : O.Rev (-1) 63 105 false := cyclic (by decide) (by decide) check.1
  obtain ⟨f,b⟩ := rev (-1) (by decide)
  have cap : Ceiling 63 4096 105 f := by
    refine ⟨fun t _ => (b t).2.1,fun t _ => ?_,?_⟩
    · have := (b t).1;omega
    intro t _ r lo
    have := (b t).2.2 r lo (by intro bad;cases bad)
    unfold ZeroCycle.Short.Radix.F at this;omega
  suffices run : ∀ n k v, k+n=I → n≤4096 → Path a i x k v → I≤v+1+f n →
      ∃ z, Path a i x I z ∧ z<I ∧ I≤z+106 from
    run (I-j) j y (by omega) (by omega) hit (by omega)
  intro n
  induction n with
  | zero =>
    intro k v eq _ p g
    rw [Nat.add_zero] at eq;subst k
    have := cap.bound 0 (by decide)
    exact ⟨v,p,(up I v p (Nat.le_refl _)).2.2 rfl,by omega⟩
  | succ n ih =>
    intro k v eq small t lo
    obtain ⟨z,e,hz⟩ := nextRetained ha room target align cap (fun m => (b m).1)
      (by omega : k+1+n=I) small lo (up k v t (by omega)).1
    exact ih (k+1) z (by omega) (by omega) (t.trans (.step e (.refl _ _))) hz

end Classification.Octal.Ascend
