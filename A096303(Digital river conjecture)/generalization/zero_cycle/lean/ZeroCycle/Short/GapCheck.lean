import ZeroCycle.Short.Walk
namespace ZeroCycle.Short

def bias (d : Nat) := 2*B d+1
def gapLen (d : Nat) := (if d=5 then 2 else 4)*B d
def gapTarget (d : Nat) := if d=5 then 930 else (d*8+1)*((d+1)^2+2*(d+1))
def fx5 (b x : Nat) := x+x%b+ds b (x/b)
def upRound (d y i : Nat) := y+(i+d*(y+1)-y)%d

def lowerF (d b z : Nat) :=
  min (fx5 b z) (min (fx5 b (z+d)) (min (fx5 b (z+2*d))
    (min (fx5 b (z+3*d)) (fx5 b (z+4*d)))))

def nextGap (d i n : Nat) :=
  let b := d+1
  let W := bias d
  let z := upRound d (min (n-W) (b^5-8*d)) i
  let pos := W+d-1+lowerF d b z
  let neg := 2*B d+d*((if d=5 then 6 else 9)+1)-2-
    upper d b (2*B d-n) (d-1-i%d)
  (if W≤n then pos else min pos neg)-ds b i

def descend (d a : Nat) : Nat → Nat → Nat
  | 0,x => x
  | i+1,x => descend d a i (nextGap d (a+i) x)

def gapOK (d : Nat) := decide (bias d+gapTarget d≤descend d 0 (gapLen d) 0)
inductive Slice (d a n x y : Nat) : Prop where
  | check : descend d a n x=y → Slice d a n x y

theorem gapConcat {d a n m x y z : Nat}
    (l : Slice d a n y z) (r : Slice d (a+n) m x y) :
    Slice d a (n+m) x z := by
  obtain ⟨l⟩ := l
  obtain ⟨r⟩ := r
  constructor
  subst z y
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc,descend,ih,descend.eq_2 d (a+n),Nat.add_assoc]

theorem gapFinish {d n z : Nat} (s : Slice d 0 n 0 z)
    (h : gapLen d=n) (q : bias d+gapTarget d≤z) : gapOK d=true := by
  obtain ⟨e⟩ := s
  unfold gapOK
  rw [h,e]
  exact decide_eq_true q

end ZeroCycle.Short
