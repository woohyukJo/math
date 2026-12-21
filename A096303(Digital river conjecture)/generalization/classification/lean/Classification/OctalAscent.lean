import Classification.OctalBoundary

namespace Classification.Octal.Ascend
variable {a c C K k i x y : Nat}

theorem prepend (bd : Boundary C K) (ht : i<64) (hx : x<64)
    (eq : y+O.s i=x+O.s x+c) (later : Reaches64 c C (i+1) y) :
    Reaches64 c C i x := by
  obtain ⟨j,v,time,high,path⟩ := later
  refine ⟨j,v,time,high,.step (y:=C+y) ?_ path⟩
  rw [bd.above i ht,bd.above x hx];omega

theorem finish (time : i≤64) (high : 64≤x) : Reaches64 c C i x :=
  ⟨C+i,C+x,by omega,by omega,.refl _ _⟩

theorem directExit (bd : Boundary C K) (t : Trial c 0 i x) : Reaches64 c C i x := by
  induction t with
  | top time high => exact finish time high
  | step time size eq _ ih => exact prepend bd time size eq ih
  | dip _ _ hk _ _ _ => omega

theorem lift (base : Case a c) (bd : Boundary C K)
    (budget : k≤K) (t : Trial c k i x) (ph : allowed a c i x=true) :
    Reaches64 c C i x := by
  induction t with
  | top time high => exact finish time high
  | step time size eq _ ih =>
    exact prepend bd time size eq (ih (nextPhase base ph eq))
  | @dip i x r size eq pos time low cost =>
    have big : 14≤K := by omega
    have room := bd.room big
    let y := K+c-(r+O.s r+O.s (i+1)+2)
    have good : threshold (i+2)≤y := by unfold y;omega
    have e : y+r+O.s r+O.s (i+1)+2=K+c := by unfold y;omega
    have py := repairPhase base ph eq bd.multiple e
    have next := direct base time py good
    obtain ⟨j,v,final,high,tail⟩ := directExit bd next
    refine ⟨j,v,final,high,.step (y:=C-1-r) ?_ (.step (y:=C+y) ?_ tail)⟩
    · rw [bd.above i (by omega),bd.above x size];omega
    rw [show C+i+1=C+(i+1) by omega,bd.above (i+1) (by omega)]
    have := bd.below big r low
    omega

/-- At the origin, the hypotheses exclude every downward exit. -/
theorem initial (base : Case a c) (hi : i≤2) (ph : allowed a c i x=true)
    (start : i=2 → c=a+1 ∨ 10≤x) : Reaches64 c 0 i x := by
  have test := entry base (by omega) ph
  have hk : weight a c i x=0 := by
    unfold weight threshold
    rw [if_pos (show i≤9 by omega)]
    split <;> omega
  rw [hk] at test
  exact directExit zero test

/-- At order two one may start through clock 3. From order three
    onward one may start through clock 9. -/
theorem aligned (base : Case a c) (bd : Boundary C K)
    (hk : 14≤K) (hi : i≤9) (early : K<21 → i≤3)
    (ph : allowed a c i x=true) : Reaches64 c C i x := by
  refine lift base bd ?_ (entry base hi ph) ph
  unfold weight
  split <;> first | omega | (split <;> omega)

end Classification.Octal.Ascend
