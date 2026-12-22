import Classification.Decimal.PairCycle.Sort.FinalStep

namespace Classification.Decimal.PairCycle.Sort

theorem locBound {h t : Nat} {y : Int} (hh : 96≤h) (hi : t<10^h)
    (lb : -((10^h:Nat):Int)≤y) (ub : y<((10^h:Nat):Int)) :
    12*10^(h+h)≤loc h t y ∧ loc h t y<10^(h+h+2) := by
  have size : 300*h+600<10^h := Reverse.growth D _ (by omega)
  have room := Nat.mul_le_mul_right (10^h) hi
  rw [Nat.succ_mul,← Nat.pow_add] at room
  unfold loc
  rw [Nat.pow_add 10 (h+h) 2]
  omega

def Phase (t : Nat) (y : Int) :=
  (y-(t:Int)+3)%9=if t%2=0 then (3:Int) else 6

/-- The two phase values alternate because the signed residue doubles,
    including on a borrow at offset e. -/
theorem tickPhase {K e t : Nat} {y : Int} (balance : K%9+1=e ∨ K%9+1=e+9)
    (pos : 0<t) (g : Phase t y) : Phase (t-1) (tick K e t y) := by
  unfold Phase at g ⊢
  rw [tick]
  split
  · have := residue y.toNat
    have := residue (t-1)
    split at g <;> split <;> omega
  have := residue (-1-y).toNat
  have := residue (t-1+e)
  split at g <;> split <;> omega

/-- The descending clock t and the ascending clock A-1-t have
    opposite parity, and the negative distance reverses the sign. -/
theorem stampFinal {h t : Nat} {y : Int} (hh : 96≤h) (hi : t<10^h)
    (neg : y<0) (g : Phase t y) :
    Stamp 3 0 1 (10^h-1-t) (-1-y).toNat := by
  have even : 2 ∣ 10^h :=
    Nat.dvd_trans (by decide : 2 ∣ 10^1) (Nat.pow_dvd_pow 10 (by omega))
  have := power h
  refine ⟨.inl rfl,?_⟩
  unfold Phase at g
  unfold Envelope.phase
  split at g <;> split <;> omega

end Classification.Decimal.PairCycle.Sort
