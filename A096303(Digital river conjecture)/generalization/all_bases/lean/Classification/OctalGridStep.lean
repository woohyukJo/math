import Classification.OctalGridClock
namespace Classification.Octal.Grid
open Cell Envelope

variable {X T Y U Z k a i j x y : Nat}

/-- The last clock prefix that might have insufficient digit cost
    is Z. Its low digits must be zero if it still fits the budget. -/
def Costly (Y Z U : Nat) :=
  O.s Y+1≤O.s Z ∧ ∀ t, Z<t → t<U → O.s Y+2≤O.s t

theorem heavy {q : Nat} (cost : Costly Y Z U)
    (lo : Z*8^12+1≤q) (hi : q<U*8^12) : O.s Y+2≤O.s q := by
  have e : O.s q=O.s (q/8^12)+O.s (q%8^12) := O.splitDigit q 12
  by_cases h : q/8^12=Z
  · have := O.s_pos (q%8^12) (by omega)
    rw [h] at e;have := cost.1;omega
  have := cost.2 (q/8^12) (by omega) (by omega)
  omega

theorem lateBlock {q : Nat} (ha : a=1 ∨ a=2) (hk : 64≤k) (lim : Y≤8^5)
    (digits : O.s Y+2≤O.s q) :
    let p := (k-20)/2
    Block a (a+1) 0 (q*8^(k-9)) (8^(k-9)) (space k Y) (8^p) (2*8^(p+4)) (8^p) := by
  intro p
  have size : 3≤p ∧ 2*p+10≤k-9 ∧ k≤2*p+21 := by unfold p;omega
  have big : 300*p+600<8^p := Reverse.growth O _ (by omega)
  have inj : O.s (space k Y)=O.s Y := by
    have eq : O.s (Y*8^(k+4)+0)=O.s Y+O.s 0 := O.prefixSum _ _ _ (O.pow_pos _)
    rw [Nat.add_zero,O.s_zero,Nat.add_zero] at eq
    exact eq
  apply translate (c':=a-1) (d':=O.s q-(O.s Y+2)) _ _ (longFloor ha size.1 size.2.1 _)
  · rw [inj];omega
  intro z hz
  have high : space k Y≤8^(k+9) := by
    have t := Nat.mul_le_mul_right (8^(k+4)) lim
    rw [← Nat.pow_add,show 5+(k+4)=k+9 by omega] at t
    exact t
  have : O.s z≤7*(k+9) := O.lowDigits (k+9) _ (by change _<8^(k+9);omega)
  omega

theorem suffix (ha : a=1 ∨ a=2) (hk : 64≤k) (lim : Y≤8^5)
    (gap : Z<U) (cost : Costly Y Z U) (lo : time k Z+slack k≤i)
    (hi : j≤time k U) (small : x≤space k Y)
    (tag : Tagged a (a+1) 0 i x) (p : Track (a+1) 0 i x j y) :
    y≤space k Y+slack k := by
  let L := 8^(k-9)
  let B := Z*8^12+1
  let n := U*8^12-B-1
  let u := (k-20)/2
  have room : B<U*8^12 := by unfold B;omega
  have eq (t : Nat) : time k t=t*8^12*L := by
    unfold time L;rw [Nat.mul_assoc,← Nat.pow_add,show 12+(k-9)=k+3 by omega]
  have start : time k Z+slack k=B*L := by unfold B;rw [eq,Nat.succ_mul];rfl
  have stop : time k U=B*L+(n+1)*L := by
    rw [← Nat.add_mul,show B+(n+1)=U*8^12 by unfold n;omega,eq]
  have blocks (t : Nat) (ht : t≤n) :
      Block a (a+1) 0 (B*L+t*L) L (space k Y+t*0) (8^u) (2*8^(u+4)) (8^u) := by
    rw [Nat.mul_zero,Nat.add_zero,← Nat.add_mul]
    apply lateBlock ha hk lim
    exact heavy cost (by unfold B;omega : Z*8^12+1≤B+t) (by unfold n at ht;omega)
  have b := concat (R:=0) (by omega) blocks
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at b
  rw [start] at lo
  rw [stop] at hi
  have v := (b lo hi (Nat.le_trans small (Nat.le_add_right _ _)) tag p).1
  have : 2*8^(u+4)<slack k := O.double (by unfold u;omega : u+4<k-9)
  omega

/-- The initial value is bounded even when its clock is later than
    the grid time. This allows a fresh entry on any subinterval. -/
def At (a k i x X T : Nat) :=
  x≤space k X+slack k ∧ ∀ ⦃j y⦄, Track (a+1) 0 i x j y →
    j≤time k T → y≤space k X+slack k

structure Arrow (X T Y U Z : Nat) : Prop where
  grow : X<Y
  range : Y≤8^5
  begins : T≤Z
  cut : Z<8^5
  price : budget X T Y Z
  wait : U≤Z ∨ Costly Y Z U

theorem move (ha : a=1 ∨ a=2) (hk : 64≤k) (tag : Tagged a (a+1) 0 i x)
    (start : At a k i x X T) (g : Arrow X T Y U Z) : At a k i x Y U := by
  have gap : space k X+slack k<space k Y := by
    have t := Nat.mul_le_mul_right (8^(k+4)) g.grow
    rw [Nat.succ_mul X] at t
    have : 8^(k-9)<8^(k+4) := O.powStrict (by omega : k-9<k+4)
    unfold space slack;omega
  have first : ∀ ⦃j y⦄, Track (a+1) 0 i x j y → j≤time k Z+slack k → y<space k Y := by
    intro j y p hi
    by_cases early : j≤time k T
    · have := start.2 p early;omega
    by_cases late : time k T≤i
    · exact exclude ha hk g.grow g.range g.begins g.cut g.price late hi start.1 tag p
    obtain ⟨v,b,c⟩ := p.cutAt (by omega : i≤time k T) (by omega)
    exact exclude ha hk g.grow g.range g.begins g.cut g.price (Nat.le_refl _) hi
      (start.2 b (Nat.le_refl _)) (b.tagged tag) c
  refine ⟨by have := start.1;omega,?_⟩
  intro j y p hi
  by_cases early : j≤time k Z+slack k
  · have := first p early;omega
  have lt : Z<U := by
    by_cases b : U≤Z
    · have : time k U≤time k Z := Nat.mul_le_mul_right _ b;omega
    omega
  have heavyClocks := g.wait.resolve_left (by omega)
  by_cases later : time k Z+slack k≤i
  · exact suffix ha hk g.range lt heavyClocks later hi (by have := start.1;omega) tag p
  obtain ⟨v,b,c⟩ := p.cutAt (by omega : i≤time k Z+slack k) (by omega)
  exact suffix ha hk g.range lt heavyClocks (Nat.le_refl _) hi
    (Nat.le_of_lt (first b (Nat.le_refl _))) (b.tagged tag) c

end Classification.Octal.Grid
