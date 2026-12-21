import Classification.OctalRetention
namespace Classification.Octal

open Ascend

/-- The required estimate is now one-sided. There is no positivity
    hypothesis beyond membership in the path being bounded. -/
def UpperBound (h a c M : Nat) :=
  ∀ i x, Early M i x → physicalLabel a i x=c → Upper h a i x

theorem ordinaryOfUpper {a c M h : Nat}
    (base : a=1 ∧ c=3 ∨ a=2 ∧ c=1) (hh : 40≤h)
    (bound : UpperBound h a c M) : OrdinaryBound h a c M := by
  have large : 262144≤8^h := Nat.pow_le_pow_right (by decide : 0<8) (by omega : 6≤h)
  let I := 8^h-8192
  have align : 8^4 ∣ I := Nat.dvd_sub (Nat.pow_dvd_pow 8 (by omega : 4≤h))
    (by decide : 8^4 ∣ 8192)
  have aligned64 := Nat.dvd_trans (by decide : 64 ∣ 8^4) align
  have pos : 0<I := by unfold I;omega
  have select : Case a a := ⟨by omega,.inl rfl⟩
  intro i x early ph
  have ok : allowed a a i x=true := by
    rw [label select,ph]
    split <;> omega
  obtain ⟨j,y,t,top,path⟩ := alignedLower select aligned64 pos early.1 ok
    (fun eq => .inr (early.2.1 eq))
  have up := bound i x early ph
  obtain ⟨z,q,lo,lim⟩ := retention (by omega) (by omega) (show I=8^h-8192 from rfl)
    align up path t top
  obtain ⟨v,start,stop,g⟩ := q.read
  refine ⟨v,start,?_,?_,?_⟩
  · intro k hk time
    have s := g k hk time
    exact ⟨(up k (v k) s.1 (Nat.le_of_lt time)).1,s.2⟩
  · change v I<I
    rw [stop];exact lo
  change I≤v I+106
  rw [stop];exact lim

/-- The two upper-bound tasks that remain for each comparison cycle. -/
def UpperTasks (p : Data) (c : Nat) :=
  ∃ L, ∀ s : Scale p, L≤s.l → ∃ M, 40≤s.h ∧ 2*(7*s.h)≤M ∧ M<8^s.h ∧
    Earlier s c M ∧ UpperBound s.h p.a c M

theorem boundsOfUpper {p : Data} {c : Nat} (base : p.a=1 ∧ c=3 ∨ p.a=2 ∧ c=1)
    (h : UpperTasks p c) : Bounds p c := by
  obtain ⟨L,t⟩ := h
  refine ⟨L,?_⟩
  intro s big
  obtain ⟨M,hh,wide,fit,g,u⟩ := t s big
  exact ⟨M,hh,wide,fit,g,ordinaryOfUpper base hh u⟩

theorem fromUpper (one : UpperTasks second 1) (three : UpperTasks first 3) (e : Nat) :
    ExactCycles 8 7 e :=
  fromBounds (boundsOfUpper (.inr ⟨rfl,rfl⟩) one) (boundsOfUpper (.inl ⟨rfl,rfl⟩) three) e

end Classification.Octal
