import Classification.Lag.Move

namespace Classification.Octal.Lag
open Grid Envelope Cell

def route : Rows := [
  (65,24,18),(67,64,42),(72,128,81),(113,464,458),(115,512,482),
  (128,576,529),(151,768,762),(153,784,778),(155,832,802),(160,896,855),
  (168,1024,968),(203,1184,1178),(205,1216,1202),(208,1280,1225),
  (216,1536,1352),(256,2048,1678),(440,3584,3545)]

instance (X T Y Z : Nat) : Decidable (budget X T Y Z) := by unfold budget;infer_instance

def rowCheck (X T Y U Z : Nat) :=
  decide (X<Y) && decide (Y≤440) && decide (T≤Z) && decide (Z<4096) &&
  decide (Z<U) && decide (U≤4096) && decide (budget X T Y Z) &&
  inspect 6 Z (U-1) (dig Y+2)

theorem rowSound {X T Y U Z : Nat} (g : rowCheck X T Y U Z=true) : Row X T Y U Z := by
  simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨⟨⟨⟨⟨⟨lt,lim⟩,beg⟩,cut⟩,stop⟩,upper⟩,price⟩,tail⟩ := g
  refine ⟨lt,lim,beg,cut,by omega,price,?_⟩
  rw [digEq Y (by omega)]
  exact fun _ lo hi => inspectSound (by omega) tail lo (by omega)

def verify : Nat → Nat → Rows → Bool
  | X,T,[] => (X==440 && T==3584)
  | X,T,(Y,U,Z)::rest => rowCheck X T Y U Z && verify Y U rest

theorem routeOK : verify 56 0 route=true := by decide +kernel

theorem chain {X T k i x : Nat} {rows : Rows}
    (lo : 2≤k) (hi : k≤64) (tag : Tagged 2 3 0 i x)
    (start : AtEnd k i x X T) (test : verify X T rows=true) : AtEnd k i x 440 3584 := by
  induction rows generalizing X T with
  | nil =>
    simp only [verify,Bool.and_eq_true,beq_iff_eq] at test
    rw [← test.1,← test.2];exact start
  | cons row rest ih =>
    obtain ⟨Y,U,Z⟩ := row
    rw [verify,Bool.and_eq_true] at test
    exact ih (move lo hi tag start (rowSound test.1)) test.2

theorem middle {k : Nat} (lo : 2≤k) (hi : k≤64) : ShortPeak (k+5) := by
  intro i x y small tag p
  have a : 8^(k+5)=8*8^(k+4) := Nat.pow_succ'
  have b : 8^(k+5)=512*8^(k+2) := by
    rw [show (512:Nat)=8^3 by decide,← Nat.pow_add,show 3+(k+2)=k+5 by omega]
  have start : AtEnd k i x 56 0 := by
    refine ⟨by omega,?_⟩
    intro z t
    have := t.time
    rw [Nat.zero_mul] at t this
    rw [t.same (by omega)];omega
  have run := fromPath p
  rw [show 7*8^(k+5)=3584*8^(k+2) by omega] at run
  have cost := (chain lo hi tag start routeOK).2 _ run
  have : 4096≤8^(k+4) := O.pow_mono (by omega : 4≤k+4)
  unfold allowance at cost
  split at cost <;> omega

end Classification.Octal.Lag
