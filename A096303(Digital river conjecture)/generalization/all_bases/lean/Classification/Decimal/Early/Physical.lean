import Classification.Decimal.Front.Dip

namespace Classification.Decimal.Early
open Ascend GateBound Clock

def Jump (m : Nat) := ∀ {x : Nat}, 10^m≤x+11*(m+2) → allowed 5 0 x=true →
  ∃ j y, j≤20*10^m ∧ 90*10^m≤y ∧ Path 5 0 x j y

/-- Adding a power below the next carry increases the digit sum by one. -/
private theorem addPower {n v : Nat} (lt : v<9*10^n) :
    D.s (10^n+v)=D.s (10^n)+D.s v := by
  have q : v/10^n<9 := (Nat.div_lt_iff_lt_mul (D.pow_pos n)).mpr lt
  have split : D.s v=D.s (v/10^n)+D.s (v%10^n) := D.splitDigit v n
  have f : D.s ((1+v/10^n)*10^n+v%10^n)=D.s (1+v/10^n)+D.s (v%10^n) :=
    D.prefixSum _ n _ (Nat.mod_lt _ (D.pow_pos n))
  rw [Nat.add_mul,Nat.one_mul,Nat.add_assoc,Nat.mul_comm (v/10^n),Nat.div_add_mod,
    D.small (1+v/10^n) (by change _<10;omega)] at f
  rw [f,split,D.small (v/10^n) (by change _<10;omega),show D.s (10^n)=1 from D.powSum n,
    Nat.add_assoc]

/-- Translate both coordinates by Q, stopping at the first output
    at least P. The corresponding repeat occurs on a row in [Q,3Q). -/
theorem highDip {m u r : Nat} {w : Int} (hm : 64≤m) (s : Scene (m+2) 3 u)
    (jump : Jump m) (p : Run D (m+2) 5 u (10^(m+1)) r w)
    (high : ((10^(m+1)+10^m:Nat):Int)≤w+((11*(m+2):Nat):Int)) : Dip (m+2) u := by
  let Q := 10^(m+1)
  have scale : Q=10*10^m := Nat.pow_succ'
  have endScale : 10^(m+2)=10*Q := Nat.pow_succ'
  have grow : 300*m+600<10^m := Reverse.growth D _ (by omega)
  change ((Q+10^m:Nat):Int)≤w+((11*(m+2):Nat):Int) at high
  let x := w.toNat-Q
  have eq : Q+x=w.toNat := by unfold x;omega
  have tag := runTag s p (by omega)
  have ph : allowed 5 0 x=true := by
    change Envelope.Tagged 5 0 Q w.toNat at tag
    unfold Envelope.Tagged Envelope.phase at tag
    unfold allowed
    rw [decide_eq_true_eq];omega
  obtain ⟨j,y,lim,top,path⟩ := jump (by omega : 10^m≤x+11*(m+2)) ph
  have clock (t : Nat) (lt : t<20*10^m) : D.s (Q+t)=D.s Q+D.s t :=
    addPower (by change t<9*Q;omega)
  have pos (v : Nat) (lt : v<90*10^m) : D.s (Q+v)=D.s Q+D.s v :=
    addPower (by change v<9*Q;omega)
  obtain ⟨l,z,time,hit,q⟩ := Speed.translate (show 5+D.s Q=5+D.s Q from rfl)
    clock pos path lim top
  rw [Nat.add_zero,eq] at q
  have run : Run D (m+2) 5 u Q r w.toNat := by
    rw [Int.toNat_of_nonneg (by omega : 0≤w)];exact p
  obtain ⟨k,v,lt,highV,prefixPath,repeatAt⟩ := GateBound.truncate s run q (by omega) (by omega)
  have b : w<((10^(m+2):Nat):Int) := runHigh D (fits D s.setup) p
  have order := prefixPath.strict (by omega)
  exact dipOfRepeat s (by change Q≤k;omega) (by change k<3*Q;omega) repeatAt

end Classification.Decimal.Early
