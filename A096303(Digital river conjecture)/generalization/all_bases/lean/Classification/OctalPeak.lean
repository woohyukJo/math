import Classification.OctalEndgame

namespace Classification.Octal.Envelope

variable {a c d i j x y H V W n m k q : Nat}

/-- The entry can be in the middle of the delayed region, so require
    the delay estimate on all prefixes ending in that region. -/
def Delay (a c d H P T : Nat) :=
  ∀ ⦃i j x y⦄, j≤T → x≤H → Tagged a c d i x → Track c d i x j y → y<P

theorem basicDelay (room : H+(7*k+c)*q<8^k) : Delay a c d H (8^k) q := by
  intro i j x y early hx _ path
  suffices y≤H+(7*k+c)*j by
    have := Nat.mul_le_mul_left (7*k+c) early
    omega
  induction path with
  | start => omega
  | @step t v w past le _ ih =>
    have b := ih (by omega)
    have := Nat.mul_le_mul_left (7*k+c) (show t≤q by omega)
    have : O.s v≤7*k := O.lowDigits k v (by change v<8^k;omega)
    rw [Nat.mul_succ]
    omega

/-- Once enough high clock digits are present, the excess over a power
    reduces to a comparison with the smaller coefficient a-1. -/
theorem peak (ha : a=1 ∨ a=2) (hc : c≤a)
    (len : n≤m) (later : q<8^(m-n)) (initial : H≤8^k)
    (floor : 7*k≤W)
    (wait : Delay a c d H (8^k) (q*8^n))
    (charge : ∀ t, q≤t → t<8^(m-n) → c+1≤a-1+d+O.s t)
    (bound : ∀ b, Bound a (a-1) b (8^n) W V W)
    (time : j≤8^m) (small : x≤H) (tag : Tagged a c d i x) (p : Track c d i x j y) :
    y≤8^k+V := by
  let z := 8^(m-n)-q-1
  have span : q*8^n+(z+1)*8^n=8^m := by
    rw [← Nat.add_mul,show q+(z+1)=8^(m-n) by unfold z;omega,← Nat.pow_add,Nat.sub_add_cancel len]
  have family (t : Nat) (ht : t≤z) :
      Block a c d (q*8^n+t*8^n) (8^n) (8^k+t*0) W V W := by
    rw [Nat.mul_zero,Nat.add_zero,← Nat.add_mul]
    have ch := charge (q+t) (by omega) (by unfold z at ht;omega)
    let D := a-1+d+O.s (q+t)-(c+1)
    apply translate (c':=a-1) (d':=D) _ _ (bound D)
    · rw [show O.s (8^k)=1 from O.powSum k];unfold D;omega
    intro v hv
    have : O.s v≤7*k := O.lowDigits k v hv
    omega
  have r := concat (R:=0) (by omega) family
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at r
  by_cases late : q*8^n≤i
  · exact (r late (by omega) (by omega) tag p).1
  by_cases early : j≤q*8^n
  · have := wait early small tag p;omega
  obtain ⟨v,l,u⟩ := p.cutAt (by omega : i≤q*8^n) (by omega)
  have lim := wait (Nat.le_refl _) small tag l
  exact (r (Nat.le_refl _) (by omega) (by omega) (l.tagged tag) u).1

/-- If the last V steps strictly decrease whenever their output is
    above B+W, a peak bound B+V forces the final bound B+W. -/
theorem drain {B N : Nat}
    (initial : H≤B+W)
    (cap : ∀ ⦃i j x y⦄, j≤N → x≤H → Tagged a c d i x → Track c d i x j y → y≤B+V)
    (fall : ∀ t v z, t<N → N≤t+V → v≤B+V → B+W<z →
      z+O.s t+d≤v+O.s v+c → z<v)
    (small : x≤H) (tag : Tagged a c d i x) (p : Track c d i x N y) :
    y≤B+W := by
  suffices g : ∀ k z, k≤N → Track c d i x k z → B+W<z →
      z+k≤B+N from by
    by_cases e : B+W<y
    · have := g N y (Nat.le_refl _) p e
      omega
    omega
  intro k
  induction k with
  | zero =>
    intro z _ path hi
    have e := path.time
    have := path.same (by omega)
    omega
  | succ k ih =>
    intro z time path high
    have e := path.time
    by_cases eq : k+1=i
    · have := path.same eq;omega
    obtain ⟨v,t,le,_⟩ := previous path rfl (by omega)
    have top := cap (by omega) small tag t
    by_cases endPart : N≤k+V
    · have less := fall k v z time endPart top high le
      have := ih v (by omega) t (by omega)
      omega
    have := cap time small tag path
    omega

end Classification.Octal.Envelope
