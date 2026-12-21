import Classification.Decimal.Lag.Defs

namespace Classification.Decimal.Lag
open Envelope

variable {n i j x y : Nat}

theorem waitBelow (room : x+(9*n+2)*(j-i)<10^n)
    (path : Track 2 0 i x j y) : y<10^n := by
  suffices y≤x+(9*n+2)*(j-i) by omega
  induction path with
  | start => simp
  | @step t v w past le _ ih =>
    have := past.time
    rw [show t+1-i=t-i+1 by omega,Nat.mul_succ] at room ⊢
    have a := ih (by omega)
    have : D.s v≤9*n := D.lowDigits n _ (by change v<10^n;omega)
    omega

theorem charge {q m : Nat} (lo : 10^m<q) (hi : q<10*10^m) : 2≤D.s q := by
  have div : q/10^m<10 := (Nat.div_lt_iff_lt_mul (D.pow_pos m)).mpr hi
  have split : D.s q=D.s (q/10^m)+D.s (q%10^m) := D.splitDigit q m
  rw [D.small _ div] at split
  have low : 1≤q/10^m := (Nat.le_div_iff_mul_le (show 0<10^m from D.pow_pos m)).mpr (by rw [Nat.one_mul];omega)
  by_cases high : 2≤q/10^m
  · omega
  have eq := Nat.div_add_mod q (10^m)
  rw [show q/10^m=1 by omega,Nat.mul_one] at eq
  have := D.s_pos (q%10^m) (by omega);omega

/-- A delayed comparison above 10^n has effective coefficient at most
    one in every remaining word. -/
theorem afterGap (hn : 22≤n) (lo : 10^n≤i) (hi : j≤10^(n+1))
    (gap : 40*x≤37*10^n) (tag : Tagged 2 0 i x) (path : Track 2 0 i x j y) :
    y≤10^n+10^(n-1) := by
  let p := (n-12)/3
  let b := 2*p+10
  let q := 10^(n-b)
  let L := 10^b
  let T := 10^n+L
  have sizes : 3≤p ∧ p+5≤n-1 ∧ p+b≤n-2 ∧ n≤3*p+14 := by unfold b p;omega
  have room : 9*n+2≤10^p := by
    have := growth p sizes.1
    omega
  have early (t z : Nat) (p' : Track 2 0 i x t z) (ht : t≤T) : z<10^n := by
    have pos : 0<10^b := D.pow_pos _
    have dt : t-i≤10^b := by change t≤10^n+10^b at ht;omega
    have bound := Nat.mul_le_mul room dt
    rw [← Nat.pow_add] at bound
    have : 10^(p+b)≤10^(n-2) := D.pow_mono (by omega : p+b≤n-2)
    have positive : 0<10^(n-2) := D.pow_pos _
    have : 10^n=100*10^(n-2) := by
      change _=10^2*10^(n-2)
      rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : 2≤n)]
    exact waitBelow (by omega) p'
  by_cases short : j≤T
  · exact Nat.le_trans (Nat.le_of_lt (early j y path short)) (Nat.le_add_right _ _)
  have power : q*L=10^n := by unfold q L;rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  have pos : 0<q := D.pow_pos _
  let a := 9*q-2
  have start : T=(q+1)*L := by rw [Nat.succ_mul,power]
  have span : T+(a+1)*L=10^(n+1) := by
    rw [start,← Nat.add_mul,show q+1+(a+1)=10*q by unfold a;omega,
      Nat.mul_assoc,power,Nat.pow_succ']
  have blocks (s : Nat) (hs : s≤a) :
      Block 2 0 (T+s*L) L (10^n+s*0) (10^p) (2*10^(p+4)) (10^p) := by
    simp only [start,← Nat.add_mul,Nat.mul_zero,Nat.add_zero]
    have e := charge (by change q<q+1+s;omega : 10^(n-b)<q+1+s)
      (by change _<10*q;unfold a at hs;omega)
    apply translate (n:=b) (c':=1) (d':=D.s (q+1+s)-2) _ _
      (longFloor weak sizes.1 (Nat.le_refl b) _)
    · rw [show D.s (10^n)=1 from D.powSum n];omega
    intro v hv
    have : D.s v≤9*n := D.lowDigits n v hv
    omega
  have g := concat (R:=0) (by omega) blocks
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at g
  have small : 2*10^(p+4)<10^(n-1) := D.double (by omega : p+4<n-1)
  by_cases late : T≤i
  · have := (g late (by omega) (by omega) tag path).1;omega
  obtain ⟨z,l,r⟩ := path.cutAt (by omega : i≤T) (by omega)
  have := early T z l (Nat.le_refl _)
  have := (g (Nat.le_refl _) (by omega) (by omega) (l.tagged tag) r).1
  omega

end Classification.Decimal.Lag
