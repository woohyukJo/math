import Classification.Decimal.PairCycle.Sync.Data

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (Phase tick)

/-- The cap of the interior v=T-1-y is T. The upper clock B is
    either 2P at the second seed, or 19P and 10P at the higher scales. -/
structure Word (k T K e B : Nat) (y : Nat → Int) extends Ribbon k T K e y where
  row : (T=10^k ∧ B=2*10^k) ∨ (T=9*10^k ∧ (B=19*10^k ∨ B=10*10^k))

def inside (T : Nat) (y : Int) := 0≤y ∧ y<(T:Int)

variable {k T K e B i j x u : Nat} {y : Nat → Int}

theorem Word.bounds (g : Word k T K e B y) :
    10^k≤T ∧ T≤B ∧ B≤19*10^k ∧ B-T≥10^k := by have := g.row;omega

theorem Word.cost (g : Word k T K e B y) (time : i<T) :
    D.s (B-1-i)+D.s i=9*k+(if T=10^k then 1 else 9) := by
  let P := 10^k
  have pos : 0<P := D.pow_pos _
  let a := i/P
  let v := i%P
  have low : v<P := Nat.mod_lt _ pos
  have eq : a*P+v=i := by unfold a v;rw [Nat.mul_comm,Nat.div_add_mod]
  have d : D.s i=D.s a+D.s v := by rw [← eq];exact D.prefixSum a k _ low
  have comp : D.s (P-1-v)+D.s v=9*k := D.complement _ _ low
  have one (q : Nat) (top : B=q*P) :
      D.s (B-1-i)+D.s i=D.s (q-1-a)+D.s a+9*k := by
    have room := g.bounds
    have lt : a<q := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
    have split : D.s ((q-1-a)*P+(P-1-v))=D.s (q-1-a)+D.s (P-1-v) :=
      D.prefixSum _ k _ (by change P-1-v<P;omega)
    have rel : (q-1-a)*P+a*P+P=q*P := by rw [← Nat.add_mul,← Nat.succ_mul,
      show (q-1-a+a).succ=q by omega]
    rw [show B-1-i=(q-1-a)*P+(P-1-v) by omega,split,d];omega
  have := Nat.zero_le a
  rcases g.row with ⟨rfl,eqB⟩|⟨rfl,eqB|eqB⟩
  · have zero : a=0 := Nat.div_eq_of_lt time
    rw [one 2 eqB,zero,if_pos rfl,D.s_zero,show D.s (2-1-0)=1 from D.small 1 (by decide)]
    omega
  · have h : a<9 := (Nat.div_lt_iff_lt_mul pos).mpr time
    rw [one 19 eqB,Ascend.digit (by omega),D.small a (by change a<10;omega),
      if_neg (by change ¬9*P=P;omega)]
    unfold Ascend.sum;omega
  · have h : a<9 := (Nat.div_lt_iff_lt_mul pos).mpr time
    rw [one 10 eqB,D.small (10-1-a) (by change _<10;omega),
      D.small a (by change a<10;omega),if_neg (by change ¬9*P=P;omega)]
    omega

theorem Word.complement (g : Word k T K e B y) (lo : x<T) :
    D.s (T-1-x)+D.s x+1=9*k+(if T=10^k then 1 else 9) := by
  rcases g.row with ⟨rfl,_⟩|⟨rfl,_⟩
  · rw [if_pos rfl]
    have : D.s (10^k-1-x)+D.s x=9*k := D.complement _ _ lo
    omega
  have pos : 0<10^k := D.pow_pos _
  let a := x/10^k
  let v := x%10^k
  have small : a<9 := (Nat.div_lt_iff_lt_mul pos).mpr lo
  have low : v<10^k := Nat.mod_lt _ pos
  have split : a*10^k+v=x := by unfold a v;rw [Nat.mul_comm,Nat.div_add_mod]
  have d : D.s x=D.s a+D.s v := by rw [← split];exact D.prefixSum a _ _ low
  have b : D.s ((8-a)*10^k+(10^k-1-v))=D.s (8-a)+D.s (10^k-1-v) :=
    D.prefixSum _ _ _ (by change _<10^k;omega)
  have h : D.s (10^k-1-v)+D.s v=9*k := D.complement _ _ low
  have z : (8-a)*10^k+a*10^k=8*10^k := by rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
  have := Nat.zero_le a
  rw [show 9*10^k-1-x=(8-a)*10^k+(10^k-1-v) by omega,b,d,
    D.small a (by change a<10;omega),D.small (8-a) (by change _<10;omega),if_neg (by omega)]
  omega

theorem Word.rule (g : Word k T K e B y) (time : i<T) (h : inside T (y (B-i))) :
    (T:Int)-1-y (B-(i+1))+(D.s i:Int)=
    (dist T (y (B-i)):Int)+D.s (dist T (y (B-i))) := by
  have := g.bounds
  have eq := g.step (B-(i+1)) (by omega)
  rw [tick,Nat.add_sub_cancel,show B-(i+1)+1=B-i by omega,if_pos h.1,
    show B-(i+1)=B-1-i by omega] at eq
  unfold inside at h
  have := g.cost time
  have := g.complement (by omega : (y (B-i)).toNat<T)
  rw [show B-(i+1)=B-1-i by omega]
  rw [show dist T (y (B-i))=T-1-(y (B-i)).toNat by unfold dist;omega];omega

theorem Word.tag (g : Word k T K e B y) (time : i≤T) (h : inside T (y (B-i))) :
    Tag 0 6 i (dist T (y (B-i))) := by
  have := g.bounds
  have ph := g.phase (B-i) (by omega)
  have := g.row
  have := power k
  have even : 2 ∣ 10^k := Nat.dvd_trans (by decide : 2 ∣ 10^1)
    (Nat.pow_dvd_pow 10 (by have := g.data.big;omega))
  unfold inside at h
  unfold Phase at ph
  unfold Tag dist
  split at ph <;> split <;> omega

end Classification.Decimal.PairCycle.Sync
