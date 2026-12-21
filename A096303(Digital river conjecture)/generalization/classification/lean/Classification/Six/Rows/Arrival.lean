import Classification.Six.Rows.Calm
import Classification.Six.Rows.Eleven

namespace Classification.Six.Rows
open Clock Fast

variable {h c p i j x y : Nat} {f : Nat → Nat}

theorem belowState (s : Sort.Scale h f) (g : State h f c p i x)
    (path : Below c (6^h) i x j y) (time : j≤6^h) (lim : y<6^h) :
    State h f c p j y := by
  have next {t v k z} (r : Below c (6^h) t v k z) : t≤k ∧ (z<6^h → v<6^h) := by
    induction r <;> omega
  induction path with
  | refl => exact g
  | @step i x z j y lo eq r ih =>
    have id : trial R h c i x=(z:Int) := by
      rw [trial,if_pos (by omega),Int.toNat_ofNat];omega
    obtain ⟨a,b⟩ := next r
    have state := advance s g (by omega) (by rw [id];have := b lim;omega)
    rw [id] at state
    exact ih state time lim

theorem fromNine (s : Sort.Scale h f) :
    ∃ z, State h f 3 2 0 z ∧ z.toNat≤6*h ∧
      R.Reaches (Sort.inner h) (pos R h (6^(h-1)) 9) (point h 3 0 z) := by
  have hh := s.big
  have size : 6^h=6*6^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have room : 300*(h-1)+600<6^(h-1) := Reverse.growth R _ (by omega)
  obtain ⟨I,v,lo,hi,small,ph,_,path⟩ := Half.second hh
  have g := posStart s (by decide : 4≤4) (by omega : I≤6^h) (by omega : v<6^h) ph
  have cut : (2*6^6+1)*6^(h-7)≤I := by
    rw [Nat.succ_mul,Nat.mul_assoc,← Nat.pow_add,show 6+(h-7)=h-1 by omega]
    omega
  obtain ⟨z,state,w,b⟩ := calm s g (by unfold Label;decide : Label 2 2) cut
    (fun t a u => by have := quietCut a u;omega) (by omega)
  refine ⟨z,switch s state (by decide),b,R.reachTrans path ?_⟩
  rw [← boundary (by decide : 0<4 ∧ 4≤4) h z]
  unfold Walk at w
  rw [point,Nat.sub_self,Nat.zero_mul,Nat.zero_add] at w
  exact w

theorem fromEleven (s : Sort.Scale h f) :
    ∃ y : Nat, State h f 3 3 0 y ∧ 4*6^(h-1)≤y+6*h+1 ∧
      y≤4*6^(h-1)+2*6^(h-8)+4 ∧
      R.Reaches (Sort.inner h) (pos R h (2*6^(h-1)+1) 11) (point h 3 0 y) := by
  have hh := s.big
  have size : 6^h=6*6^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have room : 300*(h-1)+600<6^(h-1) := Reverse.growth R _ (by omega)
  have gap : 2*6^(h-8)<6^(h-1) := R.double (by omega : h-8<h-1)
  obtain ⟨y,lo,hi,path⟩ := eleven s
  have ph : phase 4 0 (2*6^(h-1)+1) 11=3*One.code (36-(2*6^(h-1)+1)%36)%5 := by
    have d : 36 ∣ 6^(h-1) := Nat.pow_dvd_pow 6 (by omega : 2≤h-1)
    have := power (h-1)
    rw [show (2*6^(h-1)+1)%36=1 by omega]
    change (2*6^(h-1)+1+1+0+4*(11+4))%5=4
    omega
  have g := posStart s (by decide : 4≤4) (by omega : 2*6^(h-1)+1≤6^h)
    (by omega : 11<6^h) ph
  have b := belowState s g path (Nat.le_refl _) (by omega)
  refine ⟨y,switch s b (by decide),lo,hi,?_⟩
  rw [← boundary (by decide : 0<4 ∧ 4≤4) h y]
  rw [point,Nat.sub_self,Nat.zero_mul,Nat.zero_add]
  exact liftBelow hh path

end Classification.Six.Rows
