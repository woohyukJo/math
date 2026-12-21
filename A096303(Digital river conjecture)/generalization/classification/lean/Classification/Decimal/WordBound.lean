import Classification.Decimal.Cell.Delay
import Classification.Decimal.Floors
import Classification.Decimal.Endgame
import Classification.Decimal.Scan

namespace Classification.Decimal.Envelope

variable {k i x : Nat}

def margin (k : Nat) := if k=8 then 240 else 10^(k-4)

theorem prefixCost {t : Nat} (lo : 101≤t) (hi : t<1000) : 2≤D.s t := by
  have e : D.s t=D.s (t/100)+D.s (t%100) := D.splitDigit t 2
  rw [D.small (t/100) (by change _<10;omega)] at e
  by_cases h : t/100=1
  · have := D.s_pos (t%100) (by omega);omega
  omega

theorem obtainFloor (hk : 8≤k) :
    ∃ W V, 9*k≤W ∧ W≤margin k ∧ V<10^k ∧
      ∀ d, Bound 1 d (10^(k-3)) W V W := by
  by_cases small : k≤26
  · have : 10000≤10^(k-4) := D.pow_mono (by omega : 4≤k-4)
    have : 10000≤10^k := D.pow_mono (by omega : 4≤k)
    refine ⟨240,1330,by omega,by unfold margin;split <;> omega,by omega,?_⟩
    exact fun d => extendPower (by omega : 4≤k-3) weak
  let u := (k-13)/2
  have h : 3≤u ∧ 2*u+10≤k-3 ∧ k≤2*u+14 := by unfold u;omega
  have : 300*u+600<10^u := Reverse.growth D u (by unfold u;omega)
  refine ⟨10^u,2*10^(u+4),by omega,?_,D.double (by omega : u+4<k),
    longFloor weak h.1 h.2.1⟩
  rw [margin,if_neg (by omega)]
  exact D.pow_mono (by omega : u≤k-4)

theorem upperWord (data : Cell.DataOK) (hk : 8≤k) :
    Bound 2 0 (10^k) (10^(k-3)) (2*10^k-1) (10^k+margin k) := by
  obtain ⟨W,V,base,ret,lim,b⟩ := obtainFloor hk
  let L := 10^(k-3)
  have wide : 10^k=1000*L := by
    unfold L
    rw [show (1000:Nat)=10^3 by decide,← Nat.pow_add,Nat.add_sub_of_le (by omega : 3≤k)]
  have pos : 0<L := D.pow_pos _
  have family (t : Nat) (ht : t≤898) :
      Block 2 0 (101*L+t*L) L (10^k+t*0) W V W := by
    rw [Nat.mul_zero,Nat.add_zero,← Nat.add_mul]
    have ch := prefixCost (by omega : 101≤101+t) (by omega)
    apply translate (n:=k-3) (c':=1) (d':=D.s (101+t)-2) _ _ (b _)
    · rw [show D.s (10^k)=1 from D.powSum k];omega
    intro z hz
    have : D.s z≤9*k := D.lowDigits _ _ hz
    omega
  have r := concat (R:=0) (by omega) family
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at r
  have wait : Delay 2 0 L (10^k) (101*L) := Cell.delay data hk (by decide)
  intro i j x y time low tag path
  have last {t z : Nat} (late : 101*L≤t) (small : z≤10^k+W) (lab : Tagged 2 0 t z)
      (p : Track 2 0 t z j y) : y≤2*10^k-1 ∧ (j=10^k → y≤10^k+margin k) := by
    have v := r late (by omega) small lab p
    exact ⟨by omega,fun e => by have := v.2 (by omega);omega⟩
  change x≤L at low
  by_cases late : 101*L≤i
  · exact last late (by omega) tag path
  by_cases early : j≤101*L
  · have := wait early low tag path
    omega
  obtain ⟨v,l,t⟩ := path.cutAt (by omega : i≤101*L) (by omega)
  have := wait (Nat.le_refl _) low tag l
  exact last (Nat.le_refl _) (by omega) (l.tagged tag) t

end Classification.Decimal.Envelope
