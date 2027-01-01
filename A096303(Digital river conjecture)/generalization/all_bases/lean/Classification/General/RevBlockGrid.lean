import Classification.General.RevBlockBudget
import Classification.General.PrefixWindow

/-! Scale a large K by a suitable power of b. The comparison in
each resulting cell uses the same numerical tests for every order.
The centered and signed branches can share the grid when b ≥ 49. -/
namespace Classification.General.RevBlock

open Block

def first (b : Nat) := if b < 22 then b^2 else b

def start (b k j : Nat) := (j+2+(b^(k-2)-1))/b^(k-2)
def finish (b k j : Nat) := (beta b*b^(3-k)*j)/1000
def clock (w j : Nat) := j+1+w

def Grid (b k C S : Nat) (a : Int) (w : Nat) :=
  2 ≤ k ∧ k ≤ 3 ∧
  ∀ j, first b ≤ j → j < first b*b →
    start b k j ≤ b^4 ∧ finish b k j ≤ b^4 ∧ clock w j ≤ b^4 ∧
      Pay b C S a (start b k j) (finish b k j) (clock w j)

def Bracket (b K E w j m : Nat) :=
  first b ≤ j ∧ j < first b*b ∧ j*b^(m+2) ≤ K ∧ K < (j+1)*b^(m+2) ∧ E ≤ w*b^(m+2)

variable {b k c K E w j m x y s lo hi : Nat}
  {r : Obstruction.Row} {D : Data} {a A : Int} {f : Nat → Nat}

theorem first_pos (hb : 2 ≤ b) : 0 < first b := by
  unfold first
  split
  · exact Nat.pow_pos (by omega)
  omega

theorem bracket (hb : 2 ≤ b) (deep : first b*b^(s+2) ≤ K) (delay : E ≤ w*b^(s+2)) :
    ∃ j m, Bracket b K E w j m := by
  have pos : 0 < b := by omega
  obtain ⟨n,large,l,u⟩ := scaled_power_window hb (first_pos hb) deep
  let j := K/b^n
  have power : 0 < b^n := Nat.pow_pos pos
  have low : first b ≤ j := (Nat.le_div_iff_mul_le power).mpr l
  have high : j < first b*b := (Nat.div_lt_iff_lt_mul power).mpr
    (by rw [Nat.pow_succ',← Nat.mul_assoc] at u; exact u)
  refine ⟨j,n-2,?_⟩
  unfold Bracket
  rw [Nat.sub_add_cancel (by omega : 2 ≤ n)]
  exact ⟨low,high,Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul power).mp (Nat.lt_succ_self _),
    Nat.le_trans delay (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos large))⟩

theorem start_cap (hb : 2 ≤ b) (k j : Nat) : j+2 ≤ start b k j * b^(k-2) := by
  let p := b^(k-2)
  have pos : 0 < p := Nat.pow_pos (by omega)
  have last := Nat.mod_lt (j+2+(p-1)) pos
  have whole := Nat.mod_add_div (j+2+(p-1)) p
  change _ ≤ ((j+2+(p-1))/p)*p
  rw [Nat.mul_comm]
  omega

theorem Bracket.initial (h : Bracket b K E w j m) (hb : 2 ≤ b)
    (hk : 2 ≤ D.k) (init : x ≤ K+b) :
    row b D x + 1 ≤ start b D.k j*b^m := by
  have bp : 0 < b := by omega
  have firstBound : x < (j+2)*b^(m+2) := by
    have more := Nat.pow_le_pow_right bp (by omega : 1 ≤ m+2)
    rw [Nat.pow_one] at more
    have top := h.2.2.2.1
    rw [Nat.succ_mul (j+1)]
    omega
  apply (Nat.div_lt_iff_lt_mul (size_pos D hb)).mpr
  have bound := Nat.mul_le_mul_right (b^(m+2)) (start_cap hb D.k j)
  rw [Nat.mul_assoc,← Nat.pow_add,show D.k-2+(m+2)=m+D.k by omega,Nat.pow_add b m D.k,
    ← Nat.mul_assoc (start _ _ _)] at bound
  exact Nat.lt_of_lt_of_le firstBound bound

theorem Bracket.terminal (h : Bracket b K E w j m) (hb : 2 ≤ b)
    (hk : D.k ≤ 3) (fail : beta b*b*K ≤ 1000*y) :
    finish b D.k j*b^m ≤ row b D y := by
  apply (Nat.le_div_iff_mul_le (size_pos D hb)).mpr
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1000)
  have fee : 1000*finish b D.k j ≤ beta b*b^(3-D.k)*j := Nat.mul_div_le _ _
  calc
    _ = (1000*finish b D.k j)*(b^m*b^D.k) := by unfold Data.size; ac_rfl
    _ ≤ beta b*b^(3-D.k)*j*(b^m*b^D.k) := Nat.mul_le_mul_right _ fee
    _ = beta b*j*(b^(3-D.k)*(b^m*b^D.k)) := by ac_rfl
    _ = beta b*b*(j*b^(m+2)) := by
      rw [← Nat.pow_add,← Nat.pow_add,show 3-D.k+(m+D.k)=m+2+1 by omega,Nat.pow_succ]
      ac_rfl
    _ ≤ beta b*b*K := Nat.mul_le_mul_left _ h.2.2.1
    _ ≤ _ := fail

theorem Bracket.time (h : Bracket b K E w j m) (span : hi-lo ≤ K+E) :
    hi-lo ≤ clock w j*b^(m+2) := by
  rw [clock,Nat.add_mul]
  exact Nat.le_trans span (Nat.add_le_add (Nat.le_of_lt h.2.2.2.1) h.2.2.2.2)

theorem Graph.estimate (G : Graph r D) (hr : r ∈ Obstruction.rows)
    (big : JumpBounds r.b D) (cheap : a ≤ A) (grid : Grid r.b D.k D.C D.S a w)
    (deep : first r.b*r.b^(s+2) ≤ K) (delay : E ≤ w*r.b^(s+2)) : Estimate r A E K := by
  intro lo hi f init span maxTime path
  have hb : 2 ≤ r.b := Nat.le_trans (by decide) G.base
  obtain ⟨j,m,h⟩ := bracket hb deep delay
  obtain ⟨fx,fy,ft,paid⟩ := grid.2.2 j h.1 h.2.1
  apply Nat.lt_of_not_ge
  intro fail
  exact G.impossible hr big cheap span path (h.initial hb grid.1 init)
    (h.terminal hb grid.2.1 fail) (h.time maxTime) fx fy ft paid

end Classification.General.RevBlock
