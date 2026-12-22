import Classification.Six.Rows.Tag
import Classification.Six.Rows.Start

namespace Classification.Six.Rows
open Clock

variable {h B t v : Nat} {f : Nat → Nat} {w : Int}

private theorem clockSmall (hh : 96≤h) (eq : B=2*6^(h-2)) {i : Nat} (hi : i<36) :
    R.s (B+i)=2+dig i := by
  have room : 36≤6^(h-2) := R.pow_mono (by omega : 2≤h-2)
  have e : R.s (2*6^(h-2)+i)=R.s 2+R.s i :=
    R.prefixSum _ _ _ (by change i<6^(h-2);omega)
  rw [eq,e,R.small 2 (by decide),digEq i (by omega)]

private theorem moveFour {i : Nat} {z : Int} (s : Sort.Scale h f)
    (g : State h f 3 1 i w) (lt : i<6^h) (cap : z<((6^h:Nat):Int))
    (eq : trial R h 3 i w=z) :
    State h f 3 1 (i+1) z ∧ Walk h 3 i w (i+1) z := by
  rw [← eq] at cap ⊢
  exact stateStep s g lt cap

/-- A lone position one at local clock two dips below zero at
    clock five. The borrow at the next step restores a checkpoint. -/
private theorem correctTwo (s : Sort.Scale h f) (eq : B=2*6^(h-2))
    (g : State h f 3 1 (B+2) 1) :
    State h f 3 1 (B+6) ((5*h-5:Nat):Int) ∧
    Walk h 3 (B+2) 1 (B+6) ((5*h-5:Nat):Int) := by
  have hh := s.big
  have room : 300*h+600<6^h := Reverse.growth R _ (by omega)
  have scale : 6^h=6^(h-2)*36 := by rw [show 36=6^2 by decide,← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  obtain ⟨a,p⟩ := moveFour s g (by omega) (by omega : (1:Int)<((6^h:Nat):Int)) (by
    rw [trial,if_pos (by decide),clockSmall hh eq (by decide),
      show R.s (1:Int).toNat=1 from R.small 1 (by decide)]
    decide)
  obtain ⟨b,q⟩ := moveFour s a (by omega) (by omega : (0:Int)<((6^h:Nat):Int)) (by
    rw [trial,if_pos (by decide),show B+2+1=B+3 by omega,clockSmall hh eq (by decide),
      show R.s (1:Int).toNat=1 from R.small 1 (by decide)]
    decide)
  obtain ⟨d,u⟩ := moveFour s b (by omega) (by omega : (-3:Int)<((6^h:Nat):Int)) (by
    rw [trial,if_pos (by decide),show B+2+1+1=B+4 by omega,clockSmall hh eq (by decide),
      show R.s (0:Int).toNat=0 from R.s_zero]
    decide)
  obtain ⟨e,r⟩ := moveFour s d (by omega) (by omega : ((5*h-5:Nat):Int)<((6^h:Nat):Int)) (by
    rw [trial,if_neg (by decide),show B+2+1+1+1+1=B+6 by omega,clockSmall hh eq (by decide),
      show R.s (-1-(-3:Int)).toNat=2 from R.small 2 (by decide),show dig 6=1 by decide]
    change (-3:Int)+(5*h:Nat)+3-2-((2+1:Nat):Int)=_
    omega)
  exact ⟨e,p.trans (q.trans (u.trans r))⟩

/-- The current nonnegative portion is witnessed by an exact
    coefficient-three path from a small marked entry. -/
def Recent (h i : Nat) (w : Int) :=
  0≤w → ∃ k x, x≤6*h ∧ One.Mark 3 k x ∧ Path 3 k x i w.toNat

private theorem freshFour {i : Nat} (g : State h f 3 1 i w) (small : w.toNat≤6*h) :
    Recent h i w := by
  intro pos
  have tag : Stamp 3 1 i w.toNat := by rw [Int.toNat_of_nonneg pos];exact g.tag
  exact ⟨i,w.toNat,small,tag.mark,.refl _ _⟩

private theorem atFour (s : Sort.Scale h f) (eq : B=2*6^(h-2))
    (g : State h f 3 1 B w) (recent : Recent h B w) :
    ∃ i x : Nat, i≤2 ∧ State h f 3 1 (B+i) x ∧ Walk h 3 B w (B+i) x ∧ Recent h (B+i) x := by
  by_cases pos : 0≤w
  · refine ⟨0,w.toNat,by decide,?_⟩
    rw [Int.toNat_of_nonneg pos]
    exact ⟨g,Walk.refl _ _ _ _,recent⟩
  have hh := s.big
  have room : 300*h+600<6^h := Reverse.growth R _ (by omega)
  have scale : 6^h=6^(h-2)*36 := by rw [show 36=6^2 by decide,← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  have := g.floor
  have := s.high (6^h-1-B)
  have := Sort.shortDigits hh (by omega : (-1-w).toNat≤50*h)
  let z := trial R h 3 B w
  have e : z=w+(5*h:Nat)+3-R.s (-1-w).toNat-3 := by
    unfold z
    rw [trial,if_neg pos,clockSmall hh eq (by decide),show dig 1=1 by decide]
    rfl
  obtain ⟨a,p⟩ := stateStep s g (by omega) (by change z<((6^h:Nat):Int);omega)
  by_cases high : 0≤z
  · refine ⟨1,z.toNat,by decide,?_⟩
    rw [Int.toNat_of_nonneg high]
    exact ⟨a,p,freshFour a (by change z.toNat≤6*h;omega)⟩
  have := Sort.shortDigits hh (by omega : (-1-z).toNat≤50*h)
  let y := trial R h 3 (B+1) z
  have f : y=z+(5*h:Nat)+3-R.s (-1-z).toNat-4 := by
    unfold y
    rw [trial,if_neg high,show B+1+1=B+2 by omega,clockSmall hh eq (by decide),show dig 2=2 by decide]
    rfl
  obtain ⟨b,q⟩ := stateStep s a (by omega) (by change y<((6^h:Nat):Int);omega)
  refine ⟨2,y.toNat,by decide,?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0≤y)]
  exact ⟨b,p.trans q,freshFour b (by change y.toNat≤6*h;omega)⟩

theorem beginFour {h t v : Nat} {f : Nat → Nat} (s : Sort.Scale h f)
    (g : State h f 3 1 t v) (time : t≤2*6^(h-2)+2) (small : v≤5*h+4)
    (progress : t<2*6^(h-2) → ∃ w, State h f 3 1 (2*6^(h-2)) w ∧
      Walk h 3 t v (2*6^(h-2)) w ∧ Recent h (2*6^(h-2)) w) :
    ∃ i x : Nat, i≤6 ∧ i≤x ∧ State h f 3 1 (2*6^(h-2)+i) x ∧
      Walk h 3 t v (2*6^(h-2)+i) x ∧ Recent h (2*6^(h-2)+i) x := by
  let B := 2*6^(h-2)
  have hh := s.big
  have init : ∃ i x : Nat, i≤2 ∧ State h f 3 1 (B+i) x ∧
      Walk h 3 t v (B+i) x ∧ Recent h (B+i) x := by
    by_cases late : B≤t
    · refine ⟨t-B,v,by unfold B;omega,?_⟩
      rw [Nat.add_sub_of_le late]
      exact ⟨g,Walk.refl _ _ _ _,freshFour g (by omega)⟩
    obtain ⟨w,b,p,recent⟩ := progress (by change t<B;omega)
    obtain ⟨i,x,l,state,q,tail⟩ := atFour s (B:=B) rfl b recent
    exact ⟨i,x,l,state,p.trans q,tail⟩
  obtain ⟨i,x,hi,state,path,recent⟩ := init
  by_cases ready : i≤x
  · exact ⟨i,x,by omega,ready,state,path,recent⟩
  have div : 36 ∣ B := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 6 (by omega : 2≤h-2)) 2
  have rem : B%5=2 := by unfold B;rw [Nat.mul_mod,power]
  have ph := state.tag
  unfold Stamp at ph
  rw [show (B+i)%36=i by omega] at ph
  have bad : i=2 ∧ x=1 := by
    rcases (show i=1 ∨ i=2 by omega) with e|e <;> subst i
    · rw [show One.code (36-1)=3 by decide] at ph;omega
    rw [show One.code (36-2)=1 by decide] at ph;omega
  rcases bad with ⟨rfl,rfl⟩
  obtain ⟨last,q⟩ := correctTwo s (B:=B) rfl state
  exact ⟨6,5*h-5,by decide,by omega,last,path.trans q,freshFour last (by omega)⟩

end Classification.Six.Rows
