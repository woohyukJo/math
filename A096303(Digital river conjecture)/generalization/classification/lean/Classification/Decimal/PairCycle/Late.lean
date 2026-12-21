import Classification.Decimal.PairCycle.Floors
import Classification.Decimal.PairCycle.Scan

namespace Classification.Decimal.PairCycle
open Envelope (Track growth)

variable {a c d n m i j x y p : Nat}

theorem longFloor (hp : 3≤p) (hn : 2*p+10≤n) (w : Weak a d) :
    Bound a 0 d (10^n) (10^p) (2*10^(p+4)) (10^p) :=
  floorAt (fun _ => weak) hp hn w

/-- For a delayed start the first clock digit already pays one unit.
    Phase 3 permits coefficient 1, and phase 6 permits coefficient 0. -/
theorem late (hp : 3≤p) (hn : 2*p+10≤n) (hm : n<m)
    (cost : (a=3 ∧ c≤1+d) ∨ (a=6 ∧ c≤d)) (lo : 10^n≤i) (hi : j≤10^m)
    (small : x≤10^p) (tag : Stamp a c d i x) (path : Track c d i x j y) :
    y≤2*10^(p+4) ∧ (j=10^m → y≤10^p) := by
  have t : 10≤10^(m-n) := D.pow_mono (by omega : 1≤m-n)
  have g := suffix (a:=a) (c:=c) (d:=d) (B:=0) (q:=1) (n:=n) (m:=m)
    (by omega) (by omega) (by omega) (by intro;omega) (by
      intro v hv _
      have := D.s_pos v hv
      rw [D.s_zero]
      exact ⟨d+D.s v-c,by omega,by unfold Weak;omega⟩)
    (fun _ h => longFloor hp hn h)
  rw [Nat.one_mul] at g
  have := path.time
  have h := g lo (by omega) (by omega) tag path
  exact ⟨by omega,fun e => by have := h.2 (by omega);omega⟩

/-- Scalar increment bound with a possibly delayed starting time. -/
theorem waitBelow (room : x+(9*n+c)*(j-i)<10^n)
    (path : Track c d i x j y) : y<10^n := by
  suffices y≤x+(9*n+c)*(j-i) by omega
  induction path with
  | start => simp
  | @step t v w past le _ ih =>
    have := past.time
    rw [show t+1-i=t-i+1 by omega,Nat.mul_succ] at room ⊢
    have a := ih (by omega)
    have : D.s v≤9*n := D.lowDigits n _ (by change v<10^n;omega)
    omega

/-- A delayed comparison above 10^n has effective coefficient at most
    zero in every remaining word. -/
theorem afterGap (hn : 22≤n) (lo : 10^n≤i) (hi : j≤10^(n+1))
    (gap : 40*x≤37*10^n) (cost : (a=3 ∧ c=1) ∨ (a=6 ∧ c=0))
    (tag : Stamp a c 0 i x) (path : Track c 0 i x j y) :
    y≤10^n+10^(n-1) := by
  let p := (n-12)/3
  let b := 2*p+10
  let q := 10^(n-b)
  let L := 10^b
  let T := 10^n+L
  have sizes : 3≤p ∧ p+5≤n-1 ∧ p+b≤n-2 ∧ n≤3*p+14 := by unfold b p;omega
  have room : 9*n+c≤10^p := by
    have := growth p sizes.1
    omega
  have early (t z : Nat) (p' : Track c 0 i x t z) (ht : t≤T) : z<10^n := by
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
  have endAt : 10^(n+1-b)=10*q := by
    unfold q;rw [← Nat.pow_succ',show (n-b).succ=n+1-b by omega]
  have lim : q+1<10^(n+1-b) := by omega
  have g := suffix (B:=10^n) (c:=c) (a:=a) (d:=0) (by unfold b;omega : 1≤b)
    (by omega : b≤n+1) lim (by
      intro v hv
      have : D.s v≤9*n := D.lowDigits n v hv
      omega) (by
      intro t ht lt
      have := Decimal.Lag.charge (show 10^(n-b)<t from ht) (by change t<10*q;omega)
      rw [show D.s (10^n)=1 from D.powSum n]
      exact ⟨D.s t-(c+1),by omega,by unfold Weak;omega⟩)
    (fun _ h => longFloor sizes.1 (Nat.le_refl b) h)
  rw [show (q+1)*10^b=T by change (q+1)*L=10^n+L;rw [Nat.succ_mul,power]] at g
  have t := peak (by omega) hi tag path (fun t z r b => Nat.le_of_lt (early t z r b)) g
  have : 2*10^(p+4)<10^(n-1) := D.double (by omega : p+4<n-1)
  omega

end Classification.Decimal.PairCycle
