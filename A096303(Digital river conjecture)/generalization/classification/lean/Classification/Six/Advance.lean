import Classification.Six.After

namespace Classification.Six

variable {a c m C i j x y E : Nat} {f : Nat → Nat}

/-- Return to a reached boundary by its clock, or reach the following
    multiple of 36 by its own clock. -/
def Return (c C i x : Nat) := ∃ t z, i<t ∧ Path c i x t z ∧
    ((t≤C ∧ C≤z) ∨ (t≤C+36 ∧ C+36≤z))

theorem before (mode : Mode a c) (bd : Boundary C m) (rev : Ceiling m f)
    (time : i+j=C) (room : j≤6^m) (tag : Tagged a c 0 i x)
    (neg : x<C) (low : C-1-x≤f j) : Return c C i x := by
  induction j generalizing i x with
  | zero =>
    rw [Nat.add_zero] at time
    subst i
    have := rev.bound 0
    obtain ⟨t,z,hi,top,p⟩ := after mode bd tag (by omega) neg
    exact ⟨t,z,p.strict (by omega),p,.inr ⟨hi,top⟩⟩
  | succ j ih =>
    have pos := bd.pos
    have co : 1≤c := by unfold Mode at mode;omega
    have fit := Nat.le_of_dvd pos bd.align
    have sm := size bd.order
    have cap := rev.bound (j+1)
    have now := rev.bound j
    have stay := rev.stay j _ low
    have d := leftDigits bd.align pos (by omega : C-1-x<6^m)
    rw [show C-1-(C-1-x)=x by omega] at d
    have clk := leftDigits bd.align pos (by omega : j<6^m)
    rw [show C-1-j=i by omega] at clk
    let v := x+R.s x+c-R.s i
    have eq : v+R.s i=x+R.s x+c := by unfold v;omega
    by_cases high : C≤v
    · exact ⟨i+1,v,by omega,.step eq (.refl _ _),.inl ⟨by omega,high⟩⟩
    obtain ⟨t,z,prog,p,last⟩ := ih (i:=i+1) (by omega) (by omega) (tag.next eq)
      (by omega) (by omega)
    exact ⟨t,z,by omega,.step eq p,last⟩

theorem wait (mode : Mode a c) (tag : Tagged a c 0 i x)
    (align : 36 ∣ C) (early : i<C) (top : C≤x) :
    ∃ B, 36 ∣ B ∧ B≤x ∧ Return c B i x := by
  obtain ⟨m,hm,B,t,div,drop,eq,lt,high,dig⟩ := chooseBoundary align early top
  have bd : Boundary B m := ⟨hm,div,by omega,drop⟩
  refine ⟨B,bd.div,high,?_⟩
  obtain ⟨f,rev⟩ := control hm
  have co : 1≤c := by unfold Mode at mode;omega
  have clk := leftDigits div bd.pos lt
  rw [show B-1-t=i by omega] at clk
  have := rev.fall t
  have := rev.bound t
  have := size hm
  have := Nat.le_of_dvd bd.pos div
  let v := x+R.s x+c-R.s i
  have step : v+R.s i=x+R.s x+c := by unfold v;omega
  by_cases hit : B≤v
  · exact ⟨i+1,v,by omega,.step step (.refl _ _),.inl ⟨by omega,hit⟩⟩
  obtain ⟨j,y,prog,p,endAt⟩ := before mode bd rev eq (Nat.le_of_lt lt)
    (tag.next step) (by omega) (by omega)
  exact ⟨j,y,by omega,.step step p,endAt⟩

theorem attain {i x C : Nat} (mode : Mode a c) (tag : Tagged a c 0 i x)
    (align : 36 ∣ E) (div : 36 ∣ C) (lo : i≤C) (top : C≤x) (time : i≤E) :
    ∃ j y, j≤E ∧ E≤y ∧ Path c i x j y := by
  by_cases done : E≤x
  · exact ⟨i,x,time,done,.refl _ _⟩
  have prog : ∃ B j y, i<j ∧ 36 ∣ B ∧ j≤B ∧ B≤y ∧ j≤E ∧ Path c i x j y := by
    have jump {A : Nat} (ad : 36 ∣ A) (lt : A≤x) : A+36≤E := by omega
    have next {A : Nat} (ad : 36 ∣ A) (lt : i<A) (high : A≤x) :
        ∃ B j y, i<j ∧ 36 ∣ B ∧ j≤B ∧ B≤y ∧ j≤E ∧ Path c i x j y := by
      obtain ⟨B,b,l,j,y,up,p,t⟩ := wait mode tag ad lt high
      have := jump b l
      rcases t with ⟨a,g⟩|⟨a,g⟩
      · exact ⟨B,j,y,up,b,a,g,by omega,p⟩
      exact ⟨B+36,j,y,up,Nat.dvd_add b (Nat.dvd_refl _),a,g,by omega,p⟩
    by_cases early : i<C
    · exact next div early top
    have d := Nat.dvd_add div (Nat.dvd_refl 36)
    by_cases ahead : C+36≤x
    · exact next d (by omega) ahead
    have t : C+0=i := by omega
    have z := Nat.add_sub_of_le top
    have ph := Tagged.shift (i:=0) (x:=x-C) (a:=a) (c:=c) div (by rw [t,z];exact tag)
    have r := start36 mode div ph (by decide) (by unfold Mode at mode;omega)
    unfold Reaches36 at r
    rw [t,z] at r
    obtain ⟨j,y,h,k,p⟩ := r
    exact ⟨C+36,j,y,p.strict (by omega),d,h,k,Nat.le_trans h (jump div top),p⟩
  obtain ⟨B,t,v,g,b,l,h,u,p⟩ := prog
  obtain ⟨j,y,lim,big,q⟩ := attain mode (p.tag tag) align b l h u
  exact ⟨j,y,lim,big,p.trans q⟩
termination_by E-i
decreasing_by omega

end Classification.Six
