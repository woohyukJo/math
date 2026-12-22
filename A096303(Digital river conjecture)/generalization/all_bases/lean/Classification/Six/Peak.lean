import Classification.Six.Blocks

namespace Classification.Six
variable {a c d i j x y H V W k q n m : Nat}

/-- Once each remaining clock prefix pays for the excess, concatenate
    aligned words. The initial clock may lie inside the first word. -/
theorem suffix {B c' : Nat} (pos : 1≤n) (len : n≤m) (later : q<6^(m-n))
    (inject : ∀ u<B, u+R.s u+c≤B+H+d)
    (charge : ∀ t, q≤t → t<6^(m-n) →
      c+R.s B≤c'+d+R.s t)
    (bound : ∀ b, Bound a c' b (6^n) H V H) :
    Block a c d (q*6^n) (6^m-q*6^n) B H V H := by
  let z := 6^(m-n)-q-1
  have span : q*6^n+(z+1)*6^n=6^m := by
    rw [← Nat.add_mul,show q+(z+1)=6^(m-n) by unfold z;omega,← Nat.pow_add,Nat.sub_add_cancel len]
  have family (t : Nat) (ht : t≤z) :
      Block a c d (q*6^n+t*6^n) (6^n) (B+t*0) H V H := by
    rw [Nat.mul_zero,Nat.add_zero,← Nat.add_mul]
    have := charge (q+t) (by omega) (by unfold z at ht;omega)
    apply translate pos _ _ (bound (c'+d+R.s (q+t)-(c+R.s B)))
    · omega
    intro u hu;have := inject u hu;omega
  have r := concat (r:=0) (by omega) family
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at r
  rw [show 6^m-q*6^n=(z+1)*6^n by omega]
  exact r

theorem peak {B : Nat} (pivot : x≤B) (time : j≤6^m)
    (tag : Tagged a c d i x) (path : Track c d i x j y)
    (early : ∀ t v, Track c d i x t v → t≤q → v≤B)
    (tail : Block a c d q (6^m-q) B H V H) :
    y≤B+V := by
  by_cases late : q≤i
  · exact (tail late (by omega) (by omega) tag path).1
  by_cases stop : j≤q
  · have := early _ _ path stop;omega
  obtain ⟨v,l,r⟩ := path.cutAt (by omega : i≤q) (by omega)
  have := early _ _ l (Nat.le_refl _)
  exact (tail (Nat.le_refl _) (by omega) (by omega) (l.tagged tag) r).1

/-- If the last V steps strictly decrease whenever their output is
    above B+W, a peak bound B+V forces the final bound B+W. -/
theorem drain {B N : Nat}
    (initial : H≤B+W)
    (cap : ∀ ⦃i j x y⦄, j≤N → x≤H → Tagged a c d i x → Track c d i x j y → y≤B+V)
    (fall : ∀ t v z, t<N → N≤t+V → v≤B+V → B+W<z →
      z+R.s t+d≤v+R.s v+c → z<v)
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

theorem waitBelow (room : x+(5*n+c)*(j-i)<6^n)
    (path : Track c d i x j y) : y<6^n := by
  suffices y≤x+(5*n+c)*(j-i) by omega
  induction path with
  | start => simp
  | @step t v w past le _ ih =>
    have := past.time
    rw [show t+1-i=t-i+1 by omega,Nat.mul_succ] at room ⊢
    have a := ih (by omega)
    have : R.s v≤5*n := R.lowDigits n _ (by change v<6^n;omega)
    omega

theorem twoDigits (hn : 1≤n) (lt : x≤2*6^n) : R.s x≤5*n+1 := by
  have pos : 0<6^n := R.pow_pos _
  have split : R.s x=R.s (x/6^n)+R.s (x%6^n) := R.splitDigit x n
  by_cases last : x=2*6^n
  · have e : R.s (2*6^n+0)=R.s 2+R.s 0 := R.prefixSum 2 n 0 pos
    rw [Nat.add_zero,R.s_zero,R.small 2 (by decide)] at e
    rw [last,e];omega
  have q : x/6^n<2 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have : R.s (x%6^n)≤5*n := R.lowDigits _ _ (Nat.mod_lt _ pos)
  rw [split,R.small (x/6^n) (by change _<6;omega)];omega

end Classification.Six
