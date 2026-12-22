import Classification.Decimal.Finish
import Classification.Decimal.Prefix

namespace Classification.Decimal.Scale
variable (s : Scale) {r m x : Nat}

def origin (r : Nat) := if r=0 then s.X else if r=1 then s.Y else if r=2 then s.Z else s.A

def pos (r x : Nat) := s.origin r+x-100

theorem high (r : Nat) : 100≤s.origin r := by
  have := s.aLow
  unfold origin A Z Y X
  split <;> first | omega | (split <;> first | omega | (split <;> omega))

theorem fits (hr : r<3) (low : x<100000) : s.pos r x<10^s.h := by
  have := s.xRoom
  have := s.yRoom
  have := s.zRoom
  have := s.aLow
  have := s.bLow
  have := s.nLow
  unfold pos origin
  split <;> first | omega | (split <;> first | omega | (split <;> omega))

theorem up (hr : r<3) (low : x<100000) (nonneg : 100≤x) :
    D.s (s.pos r x)=weight r+dig (x-100) := by
  rw [pos,Nat.add_sub_assoc nonneg]
  rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl
  · exact s.xPlus (by omega)
  · exact s.yPlus (by omega)
  · exact s.zPlus (by omega)

theorem down (hr : r<3) (neg : x<100) :
    s.origin r+D.s (s.pos r x)+dig (99-x)+1=s.origin (r+1)+bump r+weight r := by
  have := s.high r
  rw [pos,show s.origin r+x-100=s.origin r-1-(99-x) by omega]
  rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl
  · have := s.xMinus (by omega : 99-x<100000)
    have := s.first
    change s.X+D.s (s.X-1-(99-x))+_+1=s.Y+160+1
    unfold Y;omega
  · have := s.yMinus (by omega : 99-x<100000)
    have := s.second
    change s.Y+D.s (s.Y-1-(99-x))+_+1=s.Z+68+3
    unfold Z;omega
  have := s.zMinus (by omega : 99-x<100000)
  have := s.third
  change s.Z+D.s (s.Z-1-(99-x))+_+1=s.A+378+7
  unfold A;omega

theorem step (lim : m<100000) (hr : r<3) (low : x<100000) (ok : loss m x≤gain r x) :
    s.pos r x+D.s (s.pos r x)=s.pos (region r x) (gain r x-loss m x)+2+D.s m := by
  have := s.high r
  have := s.high (region r x)
  rw [digEq m lim]
  by_cases neg : x<100
  · have := s.down hr neg
    have : 1≤weight r := by unfold weight;split <;> first | omega | (split <;> omega)
    simp only [pos,region,gain,loss,if_pos neg] at *
    omega
  have := s.up hr low (by omega)
  simp only [pos,region,gain,loss,if_neg neg] at *
  omega

theorem initialSpec {k : Nat} (lim : m<100000) (g : initial k m r x=true) :
    Terminal.Tail D s.h 2 s.d s.target m (s.pos r x) := by
  induction m generalizing r x with
  | zero => simp [initial] at g
  | succ m ih =>
    simp only [initial,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨⟨hr,low⟩,ok⟩,next⟩ := g
    rw [Terminal.Tail]
    refine ⟨s.fits hr low,_,s.step (by omega) hr low ok,?_⟩
    split at next
    next e =>
      rw [Bool.and_eq_true,decide_eq_true_eq] at next
      rw [e,pos,Nat.add_sub_assoc next.1]
      have a := s.beforeSpec (by omega : m<100000) next.2
      rw [val,Nat.zero_mul,Nat.add_zero] at a
      exact a
    exact ih (by omega) next

end Classification.Decimal.Scale
