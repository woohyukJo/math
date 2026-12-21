import Classification.Decimal.Boundary
import Classification.Decimal.Trial

namespace Classification.Decimal.Ascend
variable {a c C K k i x y : Nat}

theorem prepend (bd : Boundary C K) (ht : i<100) (hx : x<100)
    (eq : y+D.s i=x+D.s x+c) (later : Reaches100 c C (i+1) y) :
    Reaches100 c C i x := by
  obtain ⟨j,v,time,high,path⟩ := later
  refine ⟨j,v,time,high,.step (y:=C+y) ?_ path⟩
  rw [bd.above i ht,bd.above x hx];omega

theorem finish (time : i≤100) (high : 100≤x) : Reaches100 c C i x :=
  ⟨C+i,C+x,by omega,by omega,.refl _ _⟩

theorem directExit (bd : Boundary C K) (t : Trial c 0 i x) : Reaches100 c C i x := by
  induction t with
  | top time high => exact finish time high
  | step time size eq _ ih => exact prepend bd time size eq ih
  | dip _ _ hk _ _ _ => omega

theorem lift (base : 2≤c ∧ c≤5) (bd : Boundary C K)
    (budget : k≤K) (t : Trial c k i x) (ph : allowed c i x=true) :
    Reaches100 c C i x := by
  induction t with
  | top time high => exact finish time high
  | step time size eq _ ih =>
    exact prepend bd time size eq (ih (nextPhase ph eq))
  | @dip i x r size eq pos time low cost =>
    have big : 18≤K := by omega
    have room := bd.room big
    let y := K+c-(r+D.s r+D.s (i+1)+2)
    have good : threshold (i+2)≤y := by unfold y;omega
    have e : y+r+D.s r+D.s (i+1)+2=K+c := by unfold y;omega
    have py := repairPhase ph eq bd.multiple e
    have next := direct base time py good
    obtain ⟨j,v,final,high,tail⟩ := directExit bd next
    refine ⟨j,v,final,high,.step (y:=C-1-r) ?_ (.step (y:=C+y) ?_ tail)⟩
    · rw [bd.above i (by omega),bd.above x size];omega
    rw [show C+i+1=C+(i+1) by omega,bd.above (i+1) (by omega)]
    have := bd.below big r low
    omega

/-- At the origin, the hypotheses exclude every downward exit. -/
theorem initial (base : 2≤c ∧ c≤5) (hi : i≤2) (ph : allowed c i x=true)
    (start : i=2 → 3≤c ∨ 10≤x) : Reaches100 c 0 i x := by
  have test := entry base (by omega) ph
  have hk : weight c i x=0 := by
    unfold weight threshold
    rw [if_pos (show i≤11 by omega)]
    split <;> omega
  rw [hk] at test
  exact directExit zero test

/-- At order two one may start through clock 3. Order three admits time four
    and all higher orders admit time eleven. -/
theorem aligned (base : 2≤c ∧ c≤5) (bd : Boundary C K)
    (hk : 18≤K) (hi : i≤11) (early : K<27 → i≤3) (middle : K<36 → i≤4)
    (ph : allowed c i x=true) : Reaches100 c C i x := by
  refine lift base bd ?_ (entry base hi ph) ph
  unfold weight
  split <;> first | omega | (split <;> first | omega | (split <;> omega))

end Classification.Decimal.Ascend
