import Classification.General.PreOuterWord
import Classification.General.PreShortChain

/-! LastReset §3. The long words are indexed in chronological order.
Index i corresponds to the offset d = i−2. -/
namespace Classification.General.PreLong

open Physical.Pre

def span (g : Nat) (c : Int) := ((g : Int)-c).toNat

structure Run (b H g L n : Nat) (c : Int) (allow : Int → Prop)
    (x : Nat → Nat → Nat) : Prop where
  first : 2 ≤ n
  last : n+2 ≤ span g c
  bottom : 10*b^H ≤ 10*L+8*b^(H-1)
  top : 10*L+3*b^(H-1) ≤ 10*b^H
  word : ∀ i ≤ n, Outer.Word b H L ((g:Int)+2-i) allow (x i)
  join : ∀ i < n, x (i+1) 0 = x i (b^H)
  start : x 0 0 ≤ pivotHeight b H+2*((b-1)*H)
  live : ∀ i ≤ n, ∀ t ≤ b^H, b^H ≤ 1000*x i t

structure Last (b H g n C : Nat) (c : Int) (x : Nat → Nat → Nat) (d s : Nat) : Prop where
  index : d+2 ≤ n
  after : (span g c+2-d)*b^(H-1) < s
  before : s ≤ (b-3-d)*b^(H-1)
  hit : pivotHeight b H ≤ x (d+2) s
  bound : x (d+2) s ≤ pivotHeight b H+2*((b-1)*H)
  tail : ∀ t, s < t → t ≤ b^H →
    x (d+2) t ≤ b^H+C*H ∧ x (d+2) t < pivotHeight b H
  rest : ∀ i, d+2 < i → i ≤ n → ∀ t ≤ b^H, x i t < pivotHeight b H

def Law (b g : Nat) (c : Int) (allow : Int → Prop) : Prop :=
  ∃ C N, ∀ H ≥ N, ∀ L n x, Run b H g L n c allow x → ∃ d s, Last b H g n C c x d s

end Classification.General.PreLong
