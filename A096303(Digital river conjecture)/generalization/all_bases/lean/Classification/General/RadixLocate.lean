import Classification.General.RadixObserve

/-! At a passing group the actual input clock must lie strictly inside its leading cell. This argument works at the clipped price without assuming a realized line there. -/
namespace Classification.General.Radix
namespace Observation

open Matched PreObserve LinePortion Physical.Pre

variable {b i j k h L U g T N M e m R₀ f q w p : Nat} {C A d : Int} {allow : Int → Prop}
  {o : Orbit b} {B : Nat → Nat}

theorem leading (hb : 2≤b) (large : 1≤h) (size : h^3<b^(h-1))
    (past : j*b^(h-1)<T) (bound : T≤(C+j-d).toNat*b^(h-1)+h^3)
    (cap : T<b^h) (low : d≤C) :
    ∃ q, j≤q ∧ q<b ∧ q*b^(h-1)≤T ∧ T<(q+1)*b^(h-1) ∧
      d≤C+j-q ∧ C+j-q≤C := by
  let Q := b^(h-1)
  have pos : 0<Q := Nat.pow_pos (by omega)
  let q := T/Q
  have left : q*Q≤T := Nat.div_mul_le_self _ _
  have right : T<(q+1)*Q := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have first : j≤q := (Nat.le_div_iff_mul_le pos).mpr (Nat.le_of_lt past)
  have full : b^h=b*Q := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have lt : q<b := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt left (by rwa [← full]))
  have last : q≤(C+j-d).toNat := by
    have less : q*Q<((C+j-d).toNat+1)*Q := by rw [Nat.succ_mul];unfold Q at left ⊢;omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right less)
  exact ⟨q,first,lt,left,right,by omega,by omega⟩

def Interior (b h j T q : Nat) (C d : Int) :=
  j≤q ∧ q<b ∧ d≤C+j-q ∧ C+j-q≤C ∧
    q*b^(h-1)+lag b h d (C+j-q)<T ∧ T+b^(h-2)<(q+1)*b^(h-1)

def Located (o : Orbit b) (i h : Nat) (C d : Int) :=
  ∀ j T w, 3≤j → j<b → j*b^(h-1)<T → T≤(C+j-d).toNat*b^(h-1)+h^3 →
    T<b^h → Approach o C h j i T w → ∃ q, Interior b h j T q C d

theorem locate (hb : 257≤b) (span : Wide.Span b g d) (low : d≤C) (gap : C+6≤↑g)
    (pos : 1≤g) (cap : g≤b) (peak : LinearPeak b d L (o.Group i))
    (speed : ∀ c, Realizes b c 1 (o.Group i) → ↑g≤c)
    (delay : PreTerminal.Delay b g (o.Group i)) (pass : Fast b g (o.Group i)) :
    ∃ H, ∀ h≥H, Located o i h C d := by
  have base : 128≤b := by omega
  have high : (g:Int)≤↑b := by omega
  obtain ⟨U,Z,stages⟩ := PreTerminal.stages base span.bound (by omega) (by omega) high
    (fun _ le => o.rotates i le) peak speed delay
  obtain ⟨I,late,stable⟩ := PreTerminal.stabilize stages
  have ends (k : Nat) (le : I≤k) : Ends b g (o.Group i) k := by
    intro n lo p x cases ord small path ok phase
    exact (stages k (by omega)).alternative (stable k le)
      (by omega : b-1≤n) (by omega) ord small path ok phase
  obtain ⟨V,initial⟩ := Fast.short pass base
  obtain ⟨J,test⟩ := safe hb span cap (fun _ le => o.rotates i le) peak speed
  obtain ⟨R,grow⟩ := affine_pow (by omega : 2≤b) (20*b) (20*b)
  obtain ⟨W,width⟩ := SiteTiming.cubic_small (by omega : 2≤b) b
  refine ⟨I+V+J+R+W+o.len+10+C.natAbs+b,?_⟩
  intro h large j T w hj fit past byEnd limit path
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 2≤h by omega)
  obtain ⟨lo,f,p,run,ok,phase,init⟩ := path
  have size : (k+2)^3<b^(k+2-1) := by
    have above : b*((k+2)^3+1)≤b^(k+2) := width (k+2) (by omega)
    rw [Nat.pow_succ' (n:=k+1)] at above
    exact Nat.le_of_mul_le_mul_left above (by omega)
  obtain ⟨q,first,small,left,right,floor,up⟩ := leading (by omega) (by omega)
    size past byEnd limit low
  have room : 20*(b*(k+2))≤b^(k+1) := by
    have big := grow (k+1) (by omega)
    rw [← Nat.mul_assoc,Nat.mul_succ (20*b)];omega
  have := Int.le_natAbs (a:=C)
  have fee : (C+j).toNat≤k+2 := by omega
  have := span.bound
  have law : PreObserve.Safe b g d (C+j-q) (o.Group i) k :=
    test k (by omega) _ floor (by omega)
  exact ⟨q,first,small,floor,up,two_cuts base (o.rotates i (by omega : o.len≤k+1))
    (initial _ (by omega)) (ends _ (by omega)) room fee run ok phase init
    (by omega) small left right floor (by omega) (by omega) law⟩
end Observation

end Classification.General.Radix
