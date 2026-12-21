import Classification.Terminal
import Classification.OctalCheck

namespace Classification.Octal

abbrev O := ZeroCycle.Short.radix 8 (by decide) (by decide)

theorem digEq (y : Nat) (hy : y<32768) : O.s y=dig y := by
  have f (x : Nat) : O.s x=O.s (x/8)+x%8 := O.s_div x
  rw [f y,f (y/8),f (y/8/8),f (y/8/8/8),f (y/8/8/8/8)]
  rw [show y/8/8/8/8/8=0 by omega,O.s_zero]
  unfold dig;omega

structure Scale (p : Data) where
  h : Nat
  d : Nat
  W : Nat
  L : Nat
  l : Nat
  n : Nat
  q : Nat
  width : W=7*8^l
  low : 32768≤8^l
  high : 32768≤8^n
  center : L+2100*W=((q+1)*8^n)*8^l
  up : O.s (q+1)+1=p.lo*W+p.K
  down : O.s q+2=p.lo*W+p.K
  diff : p.lo*W+7*n=p.hi*W+7*p.extra
  start : L+p.initial*W+p.rem=7*h
  change : d+p.loss=p.slope*W
  room : L+2200*W+32768<8^h
  fits : 7*h+p.a≤8^h

namespace Scale
variable {p : Data} (s : Scale p)

def val (x z : Nat) := s.L+x*s.W+z
def target := s.val p.goalX p.goalZ

theorem small {x z : Nat} (ok : valid x z=true) : s.val x z<8^s.h := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have := Nat.mul_le_mul_right s.W ok.1
  have := s.room
  unfold val;omega

theorem below {x : Nat} (hx : x<2100) :
    s.L+x*s.W=(s.q*8^s.n+(8^s.n-1-(7*(2100-x)-1)))*8^s.l := by
  have lo := s.high
  have e := s.center
  rw [Nat.succ_mul s.q (8^s.n),Nat.add_mul _ _ (8^s.l)] at e
  have lim : 7*(2100-x)≤8^s.n := by omega
  have g := Nat.mul_le_mul_right s.W (Nat.le_of_lt hx)
  have cap := Nat.mul_le_mul_right (8^s.l) (show 2100*7≤8^s.n by omega)
  rw [Nat.mul_assoc 2100,← s.width] at cap
  rw [show 8^s.n-1-(7*(2100-x)-1)=8^s.n-7*(2100-x) by omega,Nat.add_mul,
      Nat.sub_mul,Nat.mul_comm 7 (2100-x),Nat.mul_assoc (2100-x),← s.width,Nat.sub_mul]
  omega

theorem above {x : Nat} (hx : 2100≤x) :
    s.L+x*s.W=((s.q+1)*8^s.n+7*(x-2100))*8^s.l := by
  rw [Nat.add_mul,← s.center,Nat.mul_comm 7,Nat.mul_assoc (x-2100),← s.width,Nat.sub_mul]
  have := Nat.mul_le_mul_right s.W hx
  omega

theorem digits {x z : Nat} (ok : valid x z=true) :
    O.s (s.val x z)+sub x=speed p x*s.W+add p x z := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have hz : z<8^s.l := Nat.lt_of_lt_of_le ok.2 s.low
  have high := s.high
  have split (q n y : Nat) (hy : y<8^n) : O.s (q*8^n+y)=O.s q+O.s y :=
    O.prefixSum q n y hy
  unfold val sub speed add
  by_cases hx : x<2100
  · have comp : O.s (8^s.n-1-(7*(2100-x)-1))+O.s (7*(2100-x)-1)=7*s.n :=
      O.complement s.n _ (by change _<8^s.n;omega)
    rw [digEq _ (by omega : 7*(2100-x)-1<32768)] at comp
    rw [if_pos hx,if_pos hx,if_pos hx,s.below hx,split _ _ _ hz,
      split _ s.n _ (by omega),digEq z ok.2]
    have := s.down
    have := s.diff
    omega
  rw [if_neg hx,if_neg hx,if_neg hx,s.above (by omega),split _ _ _ hz,
    split _ s.n _ (by omega),digEq z ok.2,digEq (7*(x-2100)) (by omega)]
  have := s.up
  omega

end Scale
end Classification.Octal
