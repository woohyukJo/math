import Classification.General.HeightAvoid
import Classification.General.FastHeights
import Classification.General.GroupData
import Classification.General.BoundaryEntry

/-!
Combine a fixed local fast passage with finitely many translated
exceptional sets. The choice of translates may depend on the inner
placement, but must precede the choice of the outer height.
-/

namespace Classification.General

open HeightRows

variable {b e m α K T W x y L U : Nat} {A C : Int}

/-- The comparison data for a fixed outer goal. Bounds on the number
and size of translations and a negligible family suffice. Their signs
are unrestricted. A cofinal set of comparison orders suffices, since
fast_heights supplies the inner placement at every large order. -/
def ShiftControl (b e K : Nat) (C : Int) (goal : Nat → Nat → Prop) : Prop :=
  ∃ l u q j a : Nat, 0 < l ∧ l < u ∧ u ≤ q ∧ q < 2*l ∧
    ∀ d : Nat, e < d → ((d : Int)+C)%↑(b-1 : Nat) = (2 : Int)%↑(b-1 : Nat) →
      ∃ (F : Nat) (Bad : Fin F → Nat → Prop) (N c N₀ E : Nat),
        (∀ i, Negligible b (Bad i)) ∧
        ∀ H : Nat, ∃ h ≥ H, ∀ t n X Z : Nat, b^t ≤ h → h < b^(t+1) →
          N₀ < n → l*t < q*n → q*n < u*t → a+E ≤ h →
          j*b^(h-a) < X → (X-j*b^(h-a))*b^E < b^(h-a) →
          X = Z+b^(n-1)*b^n →
          ∃ moves : List (Fin F × Int), moves.length ≤ N ∧
            (∀ p ∈ moves, p.2.natAbs ≤ b^(h+c)) ∧
            ∀ r ∈ interval (b-1) (b^n) (b^n/K) Z,
              SafeAt (b-1) Bad moves r → ∀ Y, BridgeBoundary b e d r Y C → goal r Y

/-- The same height avoids the exceptional translates and joins the
prescribed window for each nonzero label. -/
theorem ShiftControl.place {goal : Nat → Nat → Prop} (control : ShiftControl b e K C goal)
    (hb : 3 ≤ b) (hD : b-1 = 2^α*m) (hm : m%2 = 1) (hK : 6*b ≤ K)
    (exit : LocalExitLaw b m T W K A) (L U : Nat) :
    ∃ d c n X Y Z Q B r i x N,
      FastPlacement b m e d c n X Y Z Q B r i x T W N A C ∧
      WindowBudget b n B L U C ∧ goal r Y := by
  obtain ⟨l,u,q,j,a,hl,hlu,huq,slope,compare⟩ := control
  obtain ⟨d,N,after,pad,ready⟩ := fast_heights hb e L U j a C hD hm hK hl hlu huq exit
  obtain ⟨F,Bad,M,c,N₀,E,thin,cofinal⟩ := compare d after pad
  obtain ⟨H₂,avoid⟩ := (UniformNegligible.of_fin thin).avoid
    (by omega : 2 ≤ b) slope huq (by omega : 0 < b-1) (by omega : 0 < K) j a M c
  obtain ⟨H₀,families⟩ := ready N₀ E
  obtain ⟨h,large,input⟩ := cofinal (H₀+H₂)
  obtain ⟨t,n,X,Z,ht,ht',hn,left,right,ha,hx,error,family⟩ :=
    families h (by omega)
  obtain ⟨moves,count,offset,good⟩ :=
    input t n X Z ht ht' hn left right ha hx error family.strip
  have top : X ≤ (j+1)*b^(h-a) := by
    have := Nat.le_mul_of_pos_right (X-j*b^(h-a)) (Nat.pow_pos (n:=E) (by omega : 0 < b))
    rw [Nat.succ_mul]
    omega
  have scale : Scale b l u q j a h (b^n) Z :=
    Scale.of_window ht ht' left right rfl family.strip top
  obtain ⟨r,_,_,sel,mem,_,_,_,_,_,safe⟩ :=
    avoid h (by omega) _ _ _ _ family.grid scale moves count offset
  obtain ⟨d',Y,i,y,p⟩ := family.placements r sel
  exact ⟨d,d',n,X,Y,Z,_,_,r,i,y,N,p,family.budget,good r mem safe Y p.edge⟩

theorem ShiftControl.meet
    (control : ShiftControl b e K C (fun r Y =>
      EarlyHit b e (b^r) Y L U x ∧ EarlyHit b e (b^r) Y L U y))
    (hb : 3 ≤ b) (hD : b-1 = 2^α*m) (hm : m%2 = 1) (hK : 6*b ≤ K)
    (exit : LocalExitLaw b m T W K A)
    (same : SameCycle m (x+e) (y+e)) (sn : (x+e)%m ≠ 0) (vn : (y+e)%m ≠ 0) :
    Meet b e x y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,p,budget,hx,hy⟩ :=
    control.place hb hD hm hK exit L U
  exact p.meet_of_hits budget same sn vn hx hy

namespace FiniteEntrance
variable {r : Obstruction.Row}

/-- The stable lift of a row cannot vanish on the odd part, even if the
full digit modulus is even. No enumeration of the odd cycles is needed. -/
theorem RowPair.nonzero_odd (p : RowPair r e x y) (hr : r ∈ Obstruction.rows)
    (hD : r.b-1 = 2^α*m) : (x+e)%m ≠ 0 ∧ (y+e)%m ≠ 0 := by
  have hd : m ∣ r.b-1 := hD ▸ Nat.dvd_mul_left _ _
  have eq : (x+e)%m = (y+e)%m := by
    rw [← Nat.mod_mod_of_dvd _ hd,p.equal,Nat.mod_mod_of_dvd _ hd]
  suffices h : (x+e)%m ≠ 0 from ⟨h,eq ▸ h⟩
  intro hx
  obtain ⟨k,_,zero⟩ := p.phase
  have per := Obstruction.row_period hr
  have hpow : r.b-1 ∣ 2^(r.ell*α)*(x+e) := by
    rw [hD]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_left _ per.pos))
      (Nat.dvd_of_mod_eq_zero hx)
  have full := congrArg (fun v => (2^(r.ell*α)*v)%(r.b-1)) zero
  dsimp only at full
  rw [Nat.mul_mod_mod, Nat.mul_add, ← Nat.add_mod_mod,
    Nat.mod_eq_zero_of_dvd hpow,Nat.add_zero,← Nat.mul_assoc,← Nat.pow_add,
    Nat.add_comm (r.ell*α) k,return_add per.hit,Nat.mul_zero,Nat.zero_mod] at full
  apply p.nonzero
  rw [← Nat.mod_add_mod, full, Nat.zero_add] at zero
  exact zero

/-- Selected-height counterpart of RowSuccess.of_progression. The only
properties of the exceptional sets used here are the stated uniform
counts and the path conclusions outside their translates. -/
theorem RowSuccess.of_shifts (hr : r ∈ Obstruction.rows) (hb : 3 ≤ r.b)
    (hD : r.b-1 = 2^α*m) (hm : m%2 = 1) (hK : 6*r.b ≤ K)
    (exit : LocalExitLaw r.b m T W K A)
    (paths : ∀ x y, RowPair r e x y → ∃ (C : Int) (L U : Nat),
      ShiftControl r.b e K C (fun h Y =>
        PhysicalPath r e (r.b^h) Y x L U ∧ PhysicalPath r e (r.b^h) Y y L U)) :
    RowSuccess r e := by
  intro x y pair
  obtain ⟨C,L,U,control⟩ := paths x y pair
  obtain ⟨_,_,_,_,Y,_,_,_,h,_,_,_,p,budget,px,py⟩ :=
    control.place hb hD hm hK exit L U
  obtain ⟨nz,nz'⟩ := pair.nonzero_odd hr hD
  have hd : m ∣ r.b-1 := hD ▸ Nat.dvd_mul_left _ _
  have same : SameCycle m (x+e) (y+e) := SameCycle.of_mod (by
    rw [← Nat.mod_mod_of_dvd _ hd,pair.equal,Nat.mod_mod_of_dvd _ hd])
  obtain ⟨t,u,eq⟩ := p.meet_of_hits budget same nz nz' (px.hit hr) (py.hit hr)
  have room := p.edge.room p.base2
  rw [← Nat.pow_add] at room
  refine ⟨h,Y,term r.b e y u,L,U,room,?_,px,py⟩
  rintro v (rfl|rfl) _
  · exact ⟨t,eq⟩
  · exact ⟨u,rfl⟩

end FiniteEntrance

end Classification.General
