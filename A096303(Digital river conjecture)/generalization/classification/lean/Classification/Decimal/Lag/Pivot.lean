import Classification.Decimal.Lag.Checkpoint

namespace Classification.Decimal.Lag
open Clock GateBound Ascend

def I (n : Nat) := 90*10^n
def B (n : Nat) := 105*10^n
def Q (n : Nat) := 100*10^n
def J (n : Nat) := 110*10^n

variable {n u i r j x y : Nat} {v w : Int}

theorem eqQ (n : Nat) : Q n=10^(n+2) := by rw [Q,Nat.pow_add,Nat.mul_comm]
theorem eqP (n : Nat) : 10^(n+3)=1000*10^n := by rw [Nat.pow_add,Nat.mul_comm]

theorem clockDigits {t : Nat} (ht : t<10*10^n) : D.s (I n+t)=9+D.s t := by
  have eq : I n=9*10^(n+1) := by rw [I,Nat.pow_succ'];omega
  rw [eq,show D.s (9*10^(n+1)+t)=D.s 9+D.s t from
    D.prefixSum 9 _ _ (by change t<10^(n+1);rw [Nat.pow_succ'];omega),D.small 9 (by decide)]

theorem pivotDigits {z : Nat} (hz : z<5*10^n) : D.s (B n+z)=6+D.s z := by
  have lt : z/10^n<5 := (Nat.div_lt_iff_lt_mul (show 0<10^n from D.pow_pos _)).mpr hz
  have g : D.s ((105+z/10^n)*10^n+z%10^n)=D.s (105+z/10^n)+D.s (z%10^n) :=
    D.prefixSum _ _ _ (Nat.mod_lt _ (D.pow_pos _))
  rw [Nat.add_mul,Nat.add_assoc,Nat.mul_comm (z/10^n),Nat.div_add_mod] at g
  have h : D.s (105+z/10^n)=6+D.s (z/10^n) := by
    rw [digEq _ (by omega),D.small _ (by change _<10;omega)]
    have := Nat.zero_le (z/10^n)
    unfold dig;omega
  rw [B,g,h,Nat.add_assoc]
  have : D.s z=D.s (z/10^n)+D.s (z%10^n) := D.splitDigit z n
  omega

theorem localTag (s : Scene (n+3) 3 u) (p : Run D (n+3) 5 u (I n+i) r ((B n+x:Nat):Int)) :
    allowed 2 i x=true := by
  have g := runTag s p (by omega)
  rw [Int.toNat_ofNat] at g
  unfold Envelope.Tagged Envelope.phase I B at g
  unfold allowed
  rw [decide_eq_true_eq];omega

/-- A fixed repeat count excludes any further repeat before the end row. -/
theorem noExtra (s : Scene (n+3) 3 u) (endAt : Run D (n+3) 5 u (Q n) r w)
    (lt : i<Q n) (p : Run D (n+3) 5 u i r v) :
    trial D (n+3) 5 i v<((10^(n+3):Nat):Int) := by
  by_cases hit : (10^(n+3):Nat)≤trial D (n+3) 5 i v
  · have time : i<10^(n+3) := by rw [eqP];unfold Q at lt;omega
    have ok := (safe D s.setup.large (fits D s.setup) s.setup.init p time).1
    have := runOrder (.repeatRow p ok hit) endAt (by omega)
    omega
  omega

theorem liftPath (s : Scene (n+3) 3 u) (endAt : Run D (n+3) 5 u (Q n) r w)
    (p : Run D (n+3) 5 u i r (x:Nat)) (path : Path 5 i x j y) (hi : j≤Q n) :
    Run D (n+3) 5 u j r (y:Nat) := by
  induction path with
  | refl => exact p
  | @step a b d t z eq tail ih =>
    have := tail.order
    have time : a<10^(n+3) := by rw [eqP];unfold Q at hi;omega
    have ok := (safe D s.setup.large (fits D s.setup) s.setup.init p time).1
    have rule : trial D (n+3) 5 a b=(d:Int) := by
      rw [trial,if_pos (by omega),Int.toNat_ofNat];omega
    apply ih _ hi
    rw [← rule]
    exact .advance p ok (noExtra s endAt (by omega) p)

def Behind (n u r : Nat) := ∀ i x, i<10^n →
  Run D (n+3) 5 u (I n+i) r ((B n+x:Nat):Int) → x+2≤i

theorem behind (s : Scene (n+3) 3 u) (endAt : Run D (n+3) 5 u (Q n) r w)
    (avoid : ∀ j y : Nat, j≤Q n → Run D (n+3) 5 u j r (y:Nat) → y<J n) :
    Behind n u r := by
  intro i x ti p
  have ph := localTag s p
  by_cases below : x<i
  · unfold allowed at ph;rw [decide_eq_true_eq] at ph;omega
  have := s.height
  have div : 100 ∣ 5*10^n := Nat.dvd_mul_left_of_dvd
    (Nat.pow_dvd_pow 10 (by omega : 2≤n)) 5
  obtain ⟨t,z,lim,high,q⟩ := checkpoint div (by omega) (by omega : i≤x) ph
  have clock (v : Nat) (hv : v<5*10^n) : D.s (I n+v)=D.s (I n)+D.s v := by
    have g := clockDigits (by omega : 0<10*10^n)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero] at g
    rw [g,clockDigits (by omega)]
  have pos (v : Nat) (hv : v<5*10^n) : D.s (B n+v)=D.s (B n)+D.s v := by
    have g := pivotDigits (by omega : 0<5*10^n)
    rw [Nat.add_zero,D.s_zero,Nat.add_zero] at g
    rw [g,pivotDigits hv]
  have price : 2+D.s (I n)=5+D.s (B n) := by
    have g := clockDigits (by omega : 0<10*10^n)
    have f := pivotDigits (by omega : 0<5*10^n)
    rw [Nat.add_zero] at g f;omega
  obtain ⟨j,y,hj,top,path⟩ := Speed.translate price clock pos q lim high
  have le : j≤Q n := by unfold Q;unfold I at hj;omega
  have := avoid j y le (liftPath s endAt p path le)
  unfold J at this;unfold B at top;omega

end Classification.Decimal.Lag
