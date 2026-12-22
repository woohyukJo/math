import Classification.Terminal

namespace Classification.Decimal

abbrev D := ZeroCycle.Short.radix 10 (by decide) (by decide)

def dig (x : Nat) := x%10+x/10%10+x/100%10+x/1000%10+x/10000%10

theorem digEq (y : Nat) (hy : y<100000) : D.s y=dig y := by
  have f (x : Nat) : D.s x=D.s (x/10)+x%10 := D.s_div x
  rw [f y,f (y/10),f (y/10/10),f (y/10/10/10),f (y/10/10/10/10)]
  rw [show y/10/10/10/10/10=0 by omega,D.s_zero]
  unfold dig;omega

structure Scale where
  l : Nat
  n : Nat
  b : Nat
  a : Nat
  h : Nat
  W : Nat
  d : Nat
  C : Nat
  wide : W=9*10^l
  height : 9*h=10^a+206
  first : 9*a=2*10^b+160
  second : 9*b=4*10^n+68
  third : 9*n=C*10^(l+5)+378
  cost : D.s C+9=W
  change : d+45=2*W
  low : 5≤l
  room : C*10^(l+5)+2000*W+100000<10^n
  gap : n+1<b
  gap' : b+1<a
  fit : a+1<h
  large : 9*h+2≤10^h

namespace Scale

def X (s : Scale) := 10^s.a
def Y (s : Scale) := s.X+2*10^s.b
def Z (s : Scale) := s.Y+4*10^s.n
def A (s : Scale) := s.Z+s.C*10^(s.l+5)
def val (s : Scale) (i z : Nat) := s.A+i*s.W+z
def target (s : Scale) := s.val 1559 8893

end Scale
end Classification.Decimal
