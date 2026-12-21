import Classification.Decimal.PairCycle.Sort.Size

namespace Classification.Decimal.PairCycle.Sort

def tick (K e t : Nat) (y : Int) : Int :=
  if 0≤y then y+D.s y.toNat+1-D.s (t-1)
  else y+K+1-D.s (-1-y).toNat-D.s (t-1+e)

def loc (h t : Nat) (y : Int) :=
  (((13*10^(h+h):Nat):Int)-((t*10^h:Nat):Int)+y).toNat

/-- The prefix is 12. The following h digits complement z, and
    the final h digits represent v. A borrow changes z by one. -/
private theorem wordSum {h z v : Nat} (hz : z<10^h) (hv : v<10^h) :
    D.s ((12*10^h+(10^h-1-z))*10^h+v)+D.s z=3+9*h+D.s v := by
  have a : D.s ((12*10^h+(10^h-1-z))*10^h+v)=D.s (12*10^h+(10^h-1-z))+D.s v :=
    D.prefixSum _ h _ hv
  have b : D.s (12*10^h+(10^h-1-z))=D.s 12+D.s (10^h-1-z) :=
    D.prefixSum _ h _ (by change _<10^h;omega)
  have d : D.s (10^h-1-z)+D.s z=9*h := D.complement h z hz
  have prefixSum : D.s 12=3 := by rw [digEq 12 (by decide)];rfl
  omega

theorem tickStep {h t : Nat} {y : Int} (hh : 96≤h) (lo : 0<t) (hi : t<10^h)
    (lb : -((10^h:Nat):Int)≤y) (ub : y<((10^h:Nat):Int)) :
    D.T (10^h-9*h-2) (loc h t y)=loc h (t-1) (tick (9*h) 1 t y) := by
  have size : 300*h+600<10^h := Reverse.growth D _ (by omega)
  have step : (t-1)*10^h+10^h=t*10^h := by
    rw [← Nat.succ_mul,show (t-1).succ=t by omega]
  have room := Nat.mul_le_mul_right (10^h) hi
  rw [Nat.succ_mul] at room
  have fit : 10^h≤10^h*10^h := Nat.le_mul_of_pos_left _ (by omega)
  have pos : (loc h t y:Int)=((13*10^(h+h):Nat):Int)-((t*10^h:Nat):Int)+y := by
    unfold loc
    rw [Nat.pow_add]
    omega
  unfold ZeroCycle.Short.Radix.T ZeroCycle.Short.Radix.F
  rw [tick]
  split
  next nonneg =>
    have eq : (12*10^h+(10^h-1-(t-1)))*10^h+y.toNat=loc h t y := by
      rw [show 10^h-1-(t-1)=10^h-t by omega,Nat.add_mul,Nat.sub_mul,Nat.mul_assoc]
      rw [Nat.pow_add] at pos
      omega
    have digit := wordSum (by omega : t-1<10^h) (by omega : y.toNat<10^h)
    rw [eq] at digit
    conv => rhs;unfold loc
    omega
  next neg =>
    let z := (-1-y).toNat
    have hz : z<10^h := by unfold z;omega
    have eq : (12*10^h+(10^h-1-t))*10^h+(10^h-1-z)=loc h t y := by
      rw [show 10^h-1-t=10^h-t-1 by omega,Nat.add_mul,Nat.sub_mul,Nat.sub_mul,
        Nat.one_mul,Nat.mul_assoc]
      rw [Nat.pow_add] at pos
      unfold z;omega
    have digit := wordSum hi (by omega : 10^h-1-z<10^h)
    rw [eq] at digit
    have rem : D.s (10^h-1-z)+D.s z=9*h := D.complement h z hz
    rw [show t-1+1=t by omega]
    conv => rhs;unfold loc
    change D.s (10^h-1-z)+D.s (-1-y).toNat=9*h at rem
    omega

theorem startLoc {h : Nat} {w : Int} (top : w<((10^h:Nat):Int)) :
    point h 0 (10^h) w=loc h (10^h-1) (-1-w) := by
  have p : (Clock.pos D h (10^h) w:Int)=(((10^h+1)*10^h:Nat):Int)-1-w :=
    Clock.posEq D _ top
  rw [Nat.succ_mul] at p
  have pos : 0<10^h := D.pow_pos _
  have fit : 10^h≤10^h*10^h := Nat.le_mul_of_pos_left _ pos
  unfold point loc
  rw [Nat.pow_add,Nat.sub_mul (10^h),Nat.one_mul]
  omega

end Classification.Decimal.PairCycle.Sort
