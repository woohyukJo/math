import Classification.Carry

namespace Classification.Gate

open ZeroCycle.Short
variable (R : Radix)
local notation "b" => R.b
local notation "D" => R.D

/-- The first passage from the current block to the next. The last
    input, as opposed to the output, must still be in the block. -/
def Cross (k d u v : Nat) : Prop :=
  ∃ t, R.Reaches d u t ∧ t<b^k ∧ R.T d t=b^k+v

theorem crossLift {k e q u v : Nat} (h : Cross R k (e+R.s q) u v) :
    R.Reaches e (q*b^k+u) ((q+1)*b^k+v) := by
  obtain ⟨t,r,lt,eq⟩ := h
  apply R.reachTrans (R.prefixReach r lt)
  refine ⟨1,?_⟩
  change R.T e _=_
  rw [R.prefixStep _ _ _ _ lt,eq,Nat.succ_mul,Nat.add_assoc]

/-- A path in local coordinates. With j+1 blocks remaining, the
    active coefficient is a+j. The last drift d applies after the carry. -/
def Chain (h a d : Nat) : Nat → Nat → Nat → Prop
  | 0,u,J => R.Reaches d u J ∧ J<b^(h+h)
  | j+1,u,J => ∃ v, Cross R (h+h) (b^h-D*h-(a+j)) u v ∧ Chain h a d j v J

theorem chainLift {e M h a d j u J : Nat}
    (large : 5≤M) (post : e+R.s (M+1)=d)
    (coeff : ∀ i≤4, e+R.s (M-i)+D*h+(a+i)=b^h)
    (hj : j≤4) (path : Chain R h a d j u J) :
    R.Reaches e ((M+1-j)*b^(h+h)+u) ((M+1)*b^(h+h)+J) := by
  induction j generalizing u with
  | zero =>
    rw [Chain,← post] at path
    exact R.prefixReach path.1 path.2
  | succ j ih =>
    rw [Chain] at path
    obtain ⟨v,t,r⟩ := path
    have loc : b^h-D*h-(a+j)=e+R.s (M-j) := by have := coeff j (by omega);omega
    rw [loc] at t
    rw [show M+1-(j+1)=M-j by omega]
    apply R.reachTrans (crossLift R t)
    rw [show M-j+1=M+1-j by omega]
    exact ih (by omega) r

def FourBlocks (e a m : Nat) (l : Nat → Nat) (c : Nat) : Prop :=
  ∀ n : Nat, ∃ h d τ J, n≤h ∧ Placement R e h a d τ ∧
    ∀ u≤b^h+D*h, l ((u+(b^h-D*h-(a+3)))%m)=c →
      Doubled b (u+(b^h-D*h-(a+3))) → Chain R h a d 4 u J

/-- Sufficient local statement for a whole nonzero label. No global
    prefix occurs in FourBlocks, and time offsets may depend on the path. -/
theorem fromChains {m p e a c : Nat} {l : Nat → Nat} (t : CycleTable m l p)
    (hm : 0<m) (dvd : m ∣ b-1) (run : FourBlocks R e a m l c) :
    OneLabel b e m l c := by
  apply fromBands R t hm dvd
  intro n
  obtain ⟨h,d,τ,J,hn,spec,localRun⟩ := run n
  obtain ⟨M,large,band,post,coeff⟩ := place R hn spec
  refine ⟨M-4,h+h,b^h+D*h,(M+1)*b^(h+h)+J,band,?_⟩
  have init : e+R.s (M-4+1)=b^h-D*h-(a+3) := by
    rw [show M-4+1=M-3 by omega]
    have := coeff 3 (by decide)
    omega
  intro u hu label db
  rw [init] at label db
  rw [show M-4+1=M+1-4 by omega]
  exact chainLift R large post coeff (by decide : 4≤4) (localRun u hu label db)

end Classification.Gate
