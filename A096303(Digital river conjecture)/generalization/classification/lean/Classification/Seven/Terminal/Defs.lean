import Classification.Seven.Exact
import Classification.Clock

namespace Classification.Seven.Terminal

def level (l : Nat) := 7^l-300*l

def next (t y : Nat) := y+R.s y-(1+R.s t)

def finish : Nat → Nat → Nat
  | 0,y => y
  | t+1,y => finish t (next t y)

def left (h : Nat) := finish 227 (6*h-22)
def right (h : Nat) := finish 185 (6*h-24)
def post (h : Nat) := left h - (right h + R.s (right h))

def Range (h u : Nat) :=
  u≤7*h ∨ (7^h≤u+7^(h-5) ∧ u≤7^h+7*h)

end Classification.Seven.Terminal
