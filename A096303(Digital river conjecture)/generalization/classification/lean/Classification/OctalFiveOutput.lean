import Classification.OctalFourth

namespace Classification.Octal.GateBound
open Clock Envelope

def SmallFive (h : Nat) :=
  Delay 2 3 0 (4*8^(h-3)+8^(h-17)) (6*8^(h-1)+8^(h-2)) (6*8^(h-1))

variable {h u n v i j x y r M : Nat} {w : Int}

/-- On [2Q,P) remove Q twice from the clock. Each removal lowers
    the coefficient by one and preserves the physical label. -/
theorem fifthBound (hh : 80≤h) (delay : SmallFive h)
    (lo : 2*8^(h-1)≤i) (hi : j≤8^h)
    (small : x≤4*8^(h-3)+8^(h-17))
    (tag : Tagged 2 5 0 i x) (path : Track 5 0 i x j y) :
    y<6*8^(h-1)+8^(h-2) := by
  have pow : 8*8^(h-1)=8^h := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have pos : 0<8^(h-1) := O.pow_pos _
  obtain ⟨lab,t⟩ := shiftOne (c:=4) (m:=h-1) (by omega) (by omega) tag path
  obtain ⟨ph,p⟩ := shiftOne (c:=3) (m:=h-1) (by omega) (by omega) lab t
  exact delay (by omega) small ph p

/-- Trace the final nonnegative segment back either to the designated
    row or to a subsequent reset or sign change. Only the advancing
    input at the designated row needs to be small. -/
theorem lastPortion (s : Scene h 2 3 u) (wide : 7*h+5≤M)
    (small : ∀ t z, Run O h 5 u i t z →
      trial O h 5 i z<((8^h:Nat):Int) → z≤(M:Int))
    (p : Run O h 5 u j r w) (lo : i≤j) (pos : 0≤w)
    (ready : i=j → trial O h 5 j w<((8^h:Nat):Int)) :
    ∃ k x, i≤k ∧ x≤M ∧ Tagged 2 5 0 k x ∧ Ascend.Path 5 k x j w.toNat := by
  induction p with
  | init =>
    have h0 : i=0 := by omega
    subst i
    have b := small _ _ .init (ready rfl)
    exact ⟨0,_,lo,by omega,runTag s .init pos,.refl _ _⟩
  | @advance t m z prev ok lt ih =>
    have next : Run O h 5 u (t+1) m (trial O h 5 t z) := .advance prev ok lt
    by_cases eq : i=t+1
    · subst i
      have b := small _ _ next (ready rfl)
      exact ⟨t+1,_,lo,by omega,runTag s next pos,.refl _ _⟩
    by_cases good : 0≤z
    · obtain ⟨k,x,l,b,g,q⟩ := ih (by omega) good (fun _ => lt)
      refine ⟨k,x,l,b,g,q.trans (.step ?_ (.refl _ _))⟩
      rw [trial,if_pos good] at pos ⊢
      omega
    refine ⟨t+1,_,lo,?_,runTag s next pos,.refl _ _⟩
    rw [trial,if_neg good,show O.D=7 from rfl];omega
  | @repeatRow t m z prev ok big _ =>
    have next : Run O h 5 u t (m+1) (trial O h 5 t z-(8^h:Nat)) := .repeatRow prev ok big
    have b := (repeatSmall O (fits O s.setup) ok big).2.2.1
    change trial O h 5 t z-((8^h:Nat):Int)<((7*h+5:Nat):Int) at b
    exact ⟨t,_,lo,by omega,runTag s next pos,.refl _ _⟩

private theorem fifthWidth (hh : 80≤h) : 7*h+5≤4*8^(h-3)+8^(h-17) := by
  have : 300*(h-3)+600<8^(h-3) := Reverse.growth O _ (by omega)
  have : 0<8^(h-17) := O.pow_pos _
  omega

private theorem fifthFrom (s : Scene h 2 3 u) (hh : 80≤h)
    (hit : Passes O h 5 u n v) (delay : SmallFive h)
    (lo : 2*8^(h-1)≤i) (hi : i<8^h)
    (small : ∀ t z, Run O h 5 u i t z →
      trial O h 5 i z<((8^h:Nat):Int) → z≤((4*8^(h-3)+8^(h-17):Nat):Int)) :
    FourthInput h v := by
  obtain ⟨r,_,w,p,ready,e⟩ := recover O s.setup hit
  change Run O h 5 u (8^h-1) r w at p
  change trial O h 5 (8^h-1) w<((8^h:Nat):Int) at ready
  change v=output O h 5 w at e
  by_cases neg : w<0
  · have := s.negative 5 u (8^h-1) r w s.setup (by omega) p
    rw [output,if_pos neg] at e
    exact .inl (by omega)
  have g := O.complement h 0 (O.pow_pos _)
  change O.s (8^h-1-0)+O.s 0=7*h at g
  rw [Nat.sub_zero,O.s_zero,Nat.add_zero] at g
  let W := trial O h 5 (8^h-1) w
  have out : v=(((8^h:Nat):Int)-1-W).toNat := by
    rw [e,output,if_neg neg]
    change (((8^h:Nat):Int)-1-w-O.s w.toNat-5+(7*h:Nat)).toNat=_
    unfold W
    rw [trial,if_pos (by omega : 0≤w),g]
    congr 1;omega
  have pow : 8*8^(h-1)=8^h := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have : 0<8^(h-2) := O.pow_pos _
  have : 0<8^(h-17) := O.pow_pos _
  right
  by_cases top : 0≤W
  · obtain ⟨k,x,l,b,tag,path⟩ := lastPortion s (fifthWidth hh) small p
      (by omega) (by omega) (fun _ => ready)
    have step : W.toNat+O.s (8^h-1)=w.toNat+O.s w.toNat+5 := by
      unfold W at *
      rw [trial,if_pos (by omega : 0≤w)] at top ⊢
      omega
    have f := fifthBound hh delay (Nat.le_trans lo l)
      (by omega : 8^h-1+1≤8^h) b tag (fromPath (path.trans (.step step (.refl _ _))))
    omega
  omega

theorem fifthOutput (s : Scene h 2 3 u) (hh : 80≤h)
    (hit : Passes O h 5 u n v) (delay : SmallFive h)
    (low : ∀ r w, Run O h 5 u (2*8^(h-1)) r w → w≤((4*8^(h-3)+8^(h-17):Nat):Int)) :
    FourthInput h v := by
  have pow : 8*8^(h-1)=8^h := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have : 0<8^(h-1) := O.pow_pos _
  exact fifthFrom s hh hit delay (Nat.le_refl _) (by omega) (fun r w g _ => low r w g)

theorem fifthRepeat (s : Scene h 2 3 u) (hh : 80≤h)
    (hit : Passes O h 5 u n v) (delay : SmallFive h)
    (rep : ∃ i, 2*8^(h-1)≤i ∧ i<8^h ∧ RepeatAt h 5 u i) :
    FourthInput h v := by
  obtain ⟨i,lo,hi,h⟩ := rep
  refine fifthFrom s hh hit delay lo hi ?_
  intro r w p ready
  have := (RunOrder.afterRepeat s.setup hi h p ready).2
  have := fifthWidth hh
  omega

end Classification.Octal.GateBound
