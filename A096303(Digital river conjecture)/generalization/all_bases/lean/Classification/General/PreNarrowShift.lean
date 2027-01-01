import Classification.General.PreNarrowPrice

/-!
Lift the target m*b^k to b^(k+1) by adding the leading digit b-m.
The phase is unchanged. In the time direction the clock is never reset.
-/
namespace Classification.General.PreNarrow
open Mass Matched LinePortion LinePrice DigitBand

variable {b m k K L : Nat} {z : Weight} {a d c A p v : Int} {allow : Int → Prop}

def rate (b m : Nat) (z : Weight) : Rate :=
  ⟨F b m z*z.n^(b-m+1),D b m z*z.q^(b-m+1)⟩

theorem shift (price : Price b m z) (low : A ≤ a-1)
    (h : OrderedCharge.Compare z ((level b z v).num*D b m z) ((level b z v).den*F b m z)
      (c-a).toNat (-(c-a)).toNat) :
    (lineRate b z (A-↑(b-m:Nat)) c v).LE (rate b m z) := by
  let i := (c-(A-↑(b-m:Nat))).toNat
  let j := (-(c-(A-↑(b-m:Nat)))).toNat
  let t := b-m+1
  have moved := OrderedCharge.Compare.move (k:=i) (l:=j+t) price.weight h
    (by unfold i j t; omega)
  let R := level b z v
  change R.num*(z.n^i*z.q^j)*(D b m z*z.q^t) ≤
    F b m z*z.n^t*(R.den*(z.q^i*z.n^j))
  calc
    _ = R.num*D b m z*z.n^i*z.q^(j+t) := by rw [Nat.pow_add z.q j t]; ac_rfl
    _ ≤ R.den*F b m z*z.q^i*z.n^(j+t) := moved
    _ = _ := by rw [Nat.pow_add z.n j t]; ac_rfl

theorem shifted_gap (price : Price b m z) (small : m < b) :
    Gap b z (rate b m z) 0 (b-1) (b-m) := by
  have save : geom z b-before z b (b-m) = z.n^(b-m)*geom z m := by
    have h := join price.weight (b-m) m
    rw [Nat.sub_add_cancel (Nat.le_of_lt small)] at h
    rw [before,Nat.sub_sub_self (Nat.le_of_lt small),h,Nat.add_sub_cancel_left]
  change F b m z*z.n^(b-m+1)*(before z b (b-1)-before z b 0) <
    D b m z*z.q^(b-m+1)*(geom z b-before z b (b-m))
  rw [before_zero,Nat.sub_zero,save]
  calc
    _ = F b m z*z.n*before z b (b-1)*z.n^(b-m) := by rw [Nat.pow_succ]; ac_rfl
    _ < D b m z*z.q*before z b m*z.n^(b-m) :=
      Nat.mul_lt_mul_of_pos_right price.gap (Nat.pow_pos price.weight.1)
    _ = _ := by rw [before,Nat.pow_succ z.q]; ac_rfl

theorem exclusion (hb : 11 ≤ b) (hm : 1 ≤ m) (small : m < b) (width : a-d = ↑m)
    (cap : a ≤ ↑((b+2)/3 : Nat))
    (rot : ∀ k, 8 ≤ k → Rotates (b^k) allow)
    (peak : LinearPeak b d L allow)
    (unit : ∀ c, Realizes b c 0 allow → a ≤ c)
    (speed : ∀ c, Realizes b c 1 allow → a+m ≤ c)
    (low : A ≤ a-1) (K : Nat) :
    ∃ N, ∀ k ≥ N, Excludes b (A-↑(b-m:Nat)) allow 0 (b-1) (b-m) K k := by
  obtain ⟨z,price⟩ := exists_price (by omega) hm small
  have limit : Bound b z (A-↑(b-m:Nat)) allow (rate b m z) :=
    fun c v line => shift price low (comparison hb small width cap price peak unit speed line)
  exact DigitBand.eventual (by omega) price.weight (by omega) (by omega) (by omega) rot
    limit (shifted_gap price small) K

theorem below (hb : 11 ≤ b) (hm : 1 ≤ m) (small : m < b)
    (excl : Excludes b (A-↑(b-m:Nat)) allow 0 (b-1) (b-m) K k)
    {lo hi : Nat} {x : Nat → Nat}
    (order : lo ≤ hi) (stop : hi ≤ (b-1)*b^k) (init : x lo ≤ K*(k+1))
    (room : K*(k+1) < b^k)
    (seg : ExactPortion b A lo hi x) (ok : allow p) (phase : PortionPhase b A lo hi x p) :
    x hi < m*b^k := by
  let Y := (b-m)*b^k
  have full : Y+m*b^k = b^(k+1) := by
    rw [Nat.pow_succ']
    unfold Y
    rw [← Nat.add_mul,Nat.sub_add_cancel (Nat.le_of_lt small)]
  have last := Nat.mul_le_mul_right (b^k) (Nat.sub_le b 1)
  rw [← Nat.pow_succ',Nat.succ_eq_add_one] at last
  have low := Nat.le_mul_of_pos_left (b^k) hm
  apply Nat.lt_of_not_ge
  intro hit
  obtain ⟨t,l,u,high,under⟩ := WidePrice.crossing order (by omega : x lo < m*b^k) hit
  have clear (i) (li : lo ≤ i) (ui : i < t) : Y+x i < b^(k+1) := by
    have := under i li ui
    omega
  obtain ⟨path,tag⟩ := WidePrice.add_head (k:=k) (by omega : 2 ≤ b)
    (seg.restrict (Nat.le_refl _) u) (phase.restrict (Nat.le_refl _) u)
    clear (b-m) rfl (by omega)
  have first : PortionHit b (A-↑(b-m:Nat)) (b^(k+1)) lo t (fun i => Y+x i)
      (b^(k+1)-t) (Y+x t-b^(k+1)) := ⟨l,path,clear,by omega,by omega⟩
  exact excl first ok tag (by rw [Nat.zero_mul]; omega)
    (by omega) (Nat.add_le_add_left init Y)

end Classification.General.PreNarrow
