import Classification.Decimal.PairCycle.Blocks

namespace Classification.Decimal.PairCycle
open Envelope (Track previous)

variable {a c d i j x y H V W k q n m : Nat}

theorem Weak.add (w : Weak a d) (b : Nat) : Weak a (d+b) := by
  unfold Weak at *;omega

/-- Once each remaining clock prefix pays for the excess, concatenate
    aligned words. The initial clock may lie inside the first word. -/
theorem suffix {B : Nat} (pos : 1≤n) (len : n≤m) (later : q<10^(m-n))
    (inject : ∀ u<B, u+D.s u+c≤B+H+d)
    (charge : ∀ t, q≤t → t<10^(m-n) →
      ∃ b, b+(c+D.s B)=d+D.s t ∧ Weak a b)
    (bound : ∀ b, Weak a b → Bound a 0 b (10^n) H V H) :
    Block a c d (q*10^n) (10^m-q*10^n) B H V H := by
  let z := 10^(m-n)-q-1
  have span : q*10^n+(z+1)*10^n=10^m := by
    rw [← Nat.add_mul,show q+(z+1)=10^(m-n) by unfold z;omega,← Nat.pow_add,Nat.sub_add_cancel len]
  have family (t : Nat) (ht : t≤z) :
      Block a c d (q*10^n+t*10^n) (10^n) (B+t*0) H V H := by
    rw [Nat.mul_zero,Nat.add_zero,← Nat.add_mul]
    obtain ⟨b,e,w⟩ := charge (q+t) (by omega) (by unfold z at ht;omega)
    apply translate pos _ _ (bound b w)
    · omega
    intro u hu;have := inject u hu;omega
  have r := concat (R:=0) (by omega) family
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at r
  rw [show 10^m-q*10^n=(z+1)*10^n by omega]
  exact r

theorem peak {B : Nat} (pivot : x≤B) (time : j≤10^m)
    (tag : Stamp a c d i x) (path : Track c d i x j y)
    (early : ∀ t v, Track c d i x t v → t≤q → v≤B)
    (tail : Block a c d (q) (10^m-(q)) B H V H) :
    y≤B+V := by
  by_cases late : q≤i
  · exact (tail late (by omega) (by omega) tag path).1
  by_cases stop : j≤q
  · have := early _ _ path stop;omega
  obtain ⟨v,l,r⟩ := path.cutAt (by omega : i≤q) (by omega)
  have := early _ _ l (Nat.le_refl _)
  exact (tail (Nat.le_refl _) (by omega) (by omega) (tag.last l) r).1

/-- If the last V steps strictly decrease whenever their output is
    above B+W, a peak bound B+V forces the final bound B+W. -/
theorem drain {B N : Nat}
    (initial : H≤B+W)
    (cap : ∀ ⦃i j x y⦄, j≤N → x≤H → Stamp a c d i x → Track c d i x j y → y≤B+V)
    (fall : ∀ t v z, t<N → N≤t+V → v≤B+V → B+W<z →
      z+D.s t+d≤v+D.s v+c → z<v)
    (small : x≤H) (tag : Stamp a c d i x) (p : Track c d i x N y) :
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

end Classification.Decimal.PairCycle
