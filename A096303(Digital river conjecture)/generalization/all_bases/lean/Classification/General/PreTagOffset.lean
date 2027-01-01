import Classification.General.PreTagScale

/-! On an early branch the first deficit is X+r. Until the cut,
each subsequent negative clock adds 2R plus a bounded error to r.
The final input at the cut removes X again. All remainders here
are independent of the width of the trailing zero field. -/
namespace Classification.General.PreTag
open PreTerminal

variable {b a k K m w E R U X n j r : Nat} {c : Mark}

def Deficit (b a w R U : Nat) (c : Mark) (j r : Nat) : Prop :=
  ∀ {k X : Nat} {x : Nat → Nat}, Packed b k w R U X → Window b a k c x →
    x (T b k-j)+X+r+1=Y b k

def Spread (E R U n r : Nat) : Prop :=
  r ≤ U+2*(n*R)+3*(n*E+E) ∧ U+2*(n*R) ≤ r+3*(n*E+E)

namespace Scale
variable (s : Scale b a K m w E R U)
include s

theorem fitOffset (hn : n ≤ K) (bounds : Spread E R U n r) : r < b^w := by
  have := s.limits
  have := s.wide
  have := s.fit
  have := s.bounds hn
  unfold Spread at bounds
  omega

theorem firstOffset (hit : c.miss=0) (lead : c.lead=j+1)
    (limit : c.lead ≤ K) (size : F b c.gain ≤ E) :
    ∃ r, Spread E R U 0 r ∧ Deficit b a w R U c j r := by
  have := s.limits
  have := s.room
  have := s.wide
  have := s.bounds (by omega : j ≤ K)
  let r := U-(F b c.gain+(a+2+digits b j))
  have val : r+(F b c.gain+(a+2+digits b j))=U := by unfold r; omega
  refine ⟨r,by unfold Spread; rw [Nat.zero_mul,Nat.zero_mul]; omega,?_⟩
  intro k X x pack path
  have small := pack.large
  have := pack.height
  have init := path.start s.hb lead hit (by unfold F at size; omega)
  omega

theorem nextOffset (limit : c.lead ≤ K) (turn : j+n+2=c.lead)
    (bounds : Spread E R U n r) (input : Deficit b a w R U c (j+1) r) :
    ∃ v, Spread E R U (n+1) v ∧ Deficit b a w R U c j v := by
  have := s.limits
  have := s.wide
  have := s.room
  have := s.bounds (by omega : j ≤ K)
  have fit := s.fitOffset (by omega : n ≤ K) bounds
  have := s.digit fit
  let v := 2*R+F b r-(b-1+a+digits b j)
  have eq : v+(b-1+a+digits b j)=2*R+F b r := by unfold v; omega
  refine ⟨v,?_,?_⟩
  · unfold Spread at *
    rw [Nat.succ_mul n R,Nat.succ_mul n E]
    unfold F at eq
    omega
  intro k X x pack path
  have prev := input pack path
  have room := pack.large
  rw [show T b k-(j+1)=T b k-1-j by omega] at prev
  have step := path.descent (j:=j) (r:=X+r) s.hb (by omega) (by omega) (by omega)
  rw [pack.split r fit] at step
  omega

theorem offset (hit : c.miss=0) (limit : c.lead ≤ K)
    (size : F b c.gain ≤ E) (turn : j+n+1=c.lead) :
    ∃ r, Spread E R U n r ∧ Deficit b a w R U c j r := by
  induction n generalizing j with
  | zero => exact s.firstOffset hit (by omega) limit size
  | succ n ih =>
    obtain ⟨r,bounds,input⟩ := ih (j:=j+1) (by omega)
    exact s.nextOffset limit (by omega) bounds input

/-- The low part at clock two is specified by a single positive
integer d, the complemented deficit at clock one. -/
theorem hitFormula (hit : c.miss=0) (pos : 0 < c.lead) (limit : c.lead ≤ K)
    (size : F b c.gain ≤ E) :
    ∃ d, d ≤ 2*(c.lead*R)+5*(K*E+E) ∧ 2*(c.lead*R) ≤ d+5*(K*E+E) ∧
    d < b^w ∧ ∀ {k X : Nat} {x : Nat → Nat}, Packed b k w R U X → Window b a k c x →
      x (T b k+2)+F b d+3=Y b k+X+U+(b-1)+a := by
  let n := c.lead-1
  obtain ⟨r,bounds,input⟩ := s.offset (n:=n) (j:=0) hit limit size (by unfold n; omega)
  have eq : c.lead*R=n*R+R := by rw [← Nat.succ_mul,show n.succ=c.lead by unfold n; omega]
  have hn : n ≤ K := by unfold n; omega
  have low := s.fitOffset hn bounds
  have := s.digit low
  have := s.bounds hn
  have := s.bounds limit
  have := s.room
  have := s.wide
  have := s.fit
  unfold Spread at bounds
  let d := 2*R+F b r+1-(U+(b-1)+a)
  have val : d+(U+(b-1)+a)=2*R+F b r+1 := by
    unfold d F
    omega
  have left : d ≤ 2*(c.lead*R)+5*(K*E+E) := by unfold F at val; omega
  have right : 2*(c.lead*R) ≤ d+5*(K*E+E) := by unfold F at val; omega
  have small : d < b^w := by omega
  refine ⟨d,left,right,small,?_⟩
  intro k X x pack path
  have start := input pack path
  rw [Nat.sub_zero] at start
  have room := pack.large
  have := pack.height
  have one := path.negative (i:=0) (r:=X+r) s.hb (by decide)
    (by simp only [Nat.add_zero]; omega) (by omega)
  simp only [Nat.add_zero] at one
  rw [pack.split r low] at one
  have two := path.negative (i:=1) (r:=d) s.hb (by decide) (by omega) (by omega)
  rw [show T b k+1+1=T b k+2 by omega] at two
  omega

end Scale
end Classification.General.PreTag
