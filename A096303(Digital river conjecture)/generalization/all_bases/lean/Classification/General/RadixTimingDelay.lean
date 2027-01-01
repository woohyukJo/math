import Classification.General.RadixTimingCut
import Classification.General.RadixGroups

/-! Turn a strict one-digit bound into the physical delay, including a cubic allowance on both the entry and the clock. No finite list of requests is needed. -/
namespace Classification.General.Radix
namespace Timing

open Mass Mass.Slack DigitBand LinePrice LinePortion Matched

variable {b k j d t w u v N T W G X E P Q M : Nat}
  {A a c slope : Int} {z : Weight} {rate : Rate} {allow : Int → Prop}

theorem allowance (hb : 2≤b) (d : Nat) :
    ∃ N, ∀ k≥N, (d+k)^3+1≤b^k := by
  obtain ⟨N,small⟩ := SiteTiming.cubic_small hb (b^d)
  refine ⟨N,?_⟩
  intro k large
  have fit := small (d+k) (by omega)
  dsimp only at fit
  rw [Nat.pow_add] at fit
  exact Nat.le_of_mul_le_mul_left fit (Nat.pow_pos (by omega))

theorem pad (b d k j E : Nat) (fit : E≤b^k) :
    j*b^(d+1+k-1)+E≤(j*b^d+1)*b^k := by
  rw [show d+1+k-1=d+k by omega,Nat.pow_add,Nat.succ_mul,Nat.mul_assoc]
  omega

theorem Strict.delay (gap : Strict b z rate v w)
    (hb : 3≤b) (hz : z.Valid) (time : v<b) (entry : w<b)
    (rotate : ∀ k, N≤k → Rotates (b^k) allow)
    (price : Bound b z A allow rate) :
    ∃ H, ∀ h≥H, SiteTiming.Delay b A allow w v h (h^3+1) := by
  obtain ⟨d,left,right,fine⟩ := gap.refine hb hz time entry
  obtain ⟨K,stop⟩ := fine.exclude hb hz (Nat.succ_pos _) left right rotate price
  obtain ⟨M,small⟩ := allowance (by omega : 2≤b) (d+1)
  refine ⟨d+1+K+M,?_⟩
  intro h large
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d+1≤h)
  intro l t x τ s p hit low ok phase
  have fit := small k (by omega)
  have top := Nat.le_trans low (pad b d k w _ fit)
  exact Nat.lt_of_le_of_lt (pad b d k v _ fit) (stop k (by omega) hit ok phase top)

def Priced (b : Nat) (A : Int) (allow : Int → Prop) (w v : Nat) :=
  v<b ∧ w<b ∧ ∃ (z : Weight) (rate : Rate),
    z.Valid ∧ Bound b z A allow rate ∧ Strict b z rate v w

theorem Priced.delay {o : Orbit b} (p : Priced b A (o.Group j) w v) :
    ∃ H, ∀ h≥H, SiteTiming.Delay b A (o.Group j) w v h (h^3+1) := by
  obtain ⟨time,entry,_,_,hz,price,gap⟩ := p
  exact gap.delay o.base hz time entry (fun _ le => o.rotate_group (Nat.lt_of_le_of_lt le (pow_grows (Nat.le_refl 2) _)) j) price
end Timing

end Classification.General.Radix
