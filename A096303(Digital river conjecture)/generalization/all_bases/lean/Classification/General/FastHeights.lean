import Classification.General.HeightRows
import Classification.General.FastPlacement

/-!
From a local fast exit to a positive proportion of suitable heights.
The outer coefficient and input window can be specified independently of
the local exit. No inference about which outer paths reach the window is
made by the placement theorem.
-/
namespace Classification.General

open HeightRows
variable {b m α e d c n X Y Z B R K Q r i x L U T W N : Nat} {A C : Int}

/-- A fixed positive fraction of the small rows and small offsets
admits a bounded fast exit at every sufficiently high order. -/
def LocalExitLaw (b m T W K : Nat) (A : Int) : Prop :=
  ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ c : Nat, (c : Int) = ↑(b^n : Nat) - ↑((b-1)*n) - A →
    FastExit b m n (b^(n-1)) c T W (b^n/K)

def WindowBudget (b n B L U : Nat) (C : Int) : Prop :=
  1+C.natAbs+2*U+L+(L-1)*((2*(b-1)+1)*n) ≤ B

theorem fixed_window_budget (hb : 2 ≤ b) (hK : 0 < K) (L U : Nat) (C : Int) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, WindowBudget b n (b^n/K) L U C := by
  let c := 1+C.natAbs+2*U+L
  let a := (L-1)*(2*(b-1)+1)
  obtain ⟨n₀,hs⟩ := affine_pow hb (K*a) (K*c)
  refine ⟨n₀,?_⟩
  intro n hn
  unfold WindowBudget
  rw [Nat.le_div_iff_mul_le hK, Nat.mul_comm, Nat.mul_add,
    ← Nat.mul_assoc (L-1), ← Nat.mul_assoc K]
  exact Nat.le_of_lt (by rw [Nat.add_comm]; exact hs n hn)

theorem square_vs_strip (hb : 2 ≤ b) (hn : 0 < n) (room : b^(n+n) ≤ X)
    (last : X = Z+b^(n-1)*b^n) : X ≤ 2*Z := by
  have full : b^(n+n) = b*(b^(n-1)*b^n) := by
    rw [← Nat.pow_add, ← Nat.pow_succ', show (n-1+n).succ = n+n by omega]
  have := Nat.mul_le_mul_right (b^(n-1)*b^n) hb
  omega

/-- All the statements here hold for *every* selected row of the height
interval. They can be combined with any independent exclusions on r. -/
structure HeightFamily (b m e d n X Z K T W N L U : Nat) (A C : Int) : Prop where
  grid : Grid (b-1) K (b^n) (b^n/K) (b^n/K/(b-1))
  strip : X = Z+b^(n-1)*b^n
  budget : WindowBudget b n (b^n/K) L U C
  placements : ∀ r ∈ selected (b-1) (b^n) (b^n/K) (b^n/K/(b-1)) Z,
    ∃ c Y i x, FastPlacement b m e d c n X Y Z (b^(n-1)) (b^n/K) r i x T W N A C

/-- If r is selected then its drift is large even in the first retained
row. This gives room for the whole internal computation. -/
theorem selected_size (G : Grid (b-1) K (b^n) B R)
    (hr : r ∈ selected (b-1) (b^n) B R Z) :
    Z+b^n ≤ (b-1)*r := by
  obtain ⟨j,u,hj,_,_,_,eq⟩ := G.coordinates hr
  have h := G.rows_large
  have s := Nat.le_mul_of_pos_left (b^n) (show 0 < j by omega)
  omega

theorem narrow_strip (hb : 2 ≤ b) (hK : 6*b ≤ K) (hn : 0 < n)
    (G : Grid (b-1) K (b^n) B R) : 5*B < b^(n-1) := by
  have h : K*B ≤ b^n := by rw [G.rows]; exact Nat.mul_div_le _ _
  have cap := Nat.le_trans (Nat.mul_le_mul_right B hK) h
  rw [Nat.mul_comm 6, Nat.mul_assoc, show b^n = b*b^(n-1) by
    rw [← Nat.pow_succ', show (n-1).succ = n by omega]] at cap
  have hi := Nat.le_of_mul_le_mul_left cap (by omega : 0 < b)
  have hB := G.rows_large
  omega

/-- For high enough inner order, a local exit at the requested scale
suffices simultaneously for every retained outer height. -/
theorem height_family_of_square (hb : 3 ≤ b) (hd : m ∣ b-1) (hm : m%2=1)
    (hK : 6*b ≤ K) (hde : e < d)
    (pad : ((d : Int)+C)%↑(b-1 : Nat) = (2 : Int)%↑(b-1 : Nat))
    (exit : LocalExitLaw b m T W K A) (L U : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ X N : Nat,
      FreeSquare b d n X (A + ↑(b-1 : Nat)) →
      AllLabels b d (b^n) X T W N m (A + ↑(b-1 : Nat)) →
      ∃ Z : Nat, HeightFamily b m e d n X Z K T W N L U A C := by
  have hb2 : 2 ≤ b := by omega
  obtain ⟨n₁,first⟩ := fixed_window_budget hb2 (by omega : 0 < K) L U C
  obtain ⟨n₂,escape⟩ := exit
  obtain ⟨r₁,big⟩ := affine_pow hb2 (2*(b-1)) 0
  let r₀ := r₁+d+C.toNat+1
  refine ⟨n₁+n₂+K*(b-1)+A.natAbs+C.natAbs+d+(b-1)*r₀+1,?_⟩
  intro n hn X N inner all
  have exp := pow_grows hb2 n
  have G := grid (by omega : 0 < b-1) (by omega : 6 ≤ K) (by omega : K*(b-1) ≤ b^n)
  obtain ⟨Z,c,last,cell⟩ := inner.last_cell hb2 (by omega)
  have cmp := square_vs_strip hb2 (by omega) inner.room last
  have thin := narrow_strip hb2 hK (by omega) G
  refine ⟨Z,G,last,first n (by omega),?_⟩
  intro r hr
  have size := selected_size G hr
  obtain ⟨i,x,hi,hi',lo,high,height⟩ := G.coordinates hr
  have late : r₀ ≤ r := by
    by_cases small : r < r₀
    · have := Nat.mul_le_mul_left (b-1) (Nat.le_of_lt small)
      omega
    omega
  unfold r₀ at late
  obtain ⟨Y,_,edge,_⟩ := BridgeBoundary.choose hb2 hde pad r (by omega)
  have hpow := big r (by omega)
  rw [Nat.mul_assoc] at hpow
  have rowcount := G.rows_large
  exact ⟨c,Y,i,x,hb,hm,hd,edge,inner,cell,last,all,escape n (by omega) c cell.cost,
    height,⟨by omega,by omega⟩,lo,high,thin,by omega,by omega⟩

/-- Arbitrary location, prescribed scale and a fixed positive proportion
of usable heights. The sole comparison hypothesis is the local fast exit. -/
theorem fast_heights {l u q : Nat} (hb : 3 ≤ b) (e L U j a : Nat) (C : Int)
    (hD : b-1 = 2^α*m) (hm : m%2=1) (hK : 6*b ≤ K)
    (hl : 0 < l) (hlu : l < u) (huq : u ≤ q)
    (exit : LocalExitLaw b m T W K A) :
    ∃ d N, e < d ∧ ((d : Int)+C)%↑(b-1 : Nat) = (2 : Int)%↑(b-1 : Nat) ∧
      ∀ N₀ F : Nat, ∃ H0 : Nat, ∀ h : Nat, H0 ≤ h →
      ∃ t n X Z : Nat, b^t ≤ h ∧ h < b^(t+1) ∧ N₀ < n ∧ l*t < q*n ∧ q*n < u*t ∧
        a+F ≤ h ∧ j*b^(h-a) < X ∧ (X-j*b^(h-a))*b^F < b^(h-a) ∧
        HeightFamily b m e d n X Z K T W N L U A C := by
  have hd : m ∣ b-1 := hD ▸ Nat.dvd_mul_left _ _
  obtain ⟨d,_,S⟩ := placement_seed hb e 1 0 (by decide) C
  obtain ⟨n₀,large⟩ := height_family_of_square hb hd hm hK S.after S.padding exit L U
  obtain ⟨N,inner⟩ := joint_rectangle hb d T W j a (A + ↑(b-1 : Nat)) hD hm hl hlu huq
  refine ⟨d,N,S.after,S.padding,?_⟩
  intro N₀ F
  obtain ⟨H0,place⟩ := inner (N₀+n₀) F
  refine ⟨H0,?_⟩
  intro h hh
  obtain ⟨t,n,X,lo,hi,hn,left,right,ha,hX,error,sq,all⟩ := place h hh
  obtain ⟨Z,family⟩ := large n (by omega) X N sq all
  exact ⟨t,n,X,Z,lo,hi,by omega,left,right,ha,hX,error,family⟩

/-- The two physical entrance estimates may have overlapping exceptional
sets. No probability or independence assumption is needed. -/
theorem HeightFamily.meet {s v : Nat} (H : HeightFamily b m e d n X Z K T W N L U A C)
    (same : SameCycle m (s+e) (v+e)) (sn : (s+e)%m ≠ 0) (vn : (v+e)%m ≠ 0)
    (covers : List (List Nat))
    (small : (covers.map List.length).sum < b^n/K*(b^n/K/(b-1)))
    (entrance : ∀ r ∈ interval (b-1) (b^n) (b^n/K) Z,
      (∀ exc ∈ covers, r ∉ exc) → ∀ Y, BridgeBoundary b e d r Y C →
      EarlyHit b e (b^r) Y L U s ∧ EarlyHit b e (b^r) Y L U v) :
    Meet b e s v := by
  obtain ⟨r,_,_,hr,mem,_,_,_,_,_,good⟩ := H.grid.avoid_union Z covers small
  obtain ⟨_,Y,_,_,placement⟩ := H.placements r hr
  obtain ⟨left,right⟩ := entrance r mem good Y placement.edge
  exact placement.meet_of_hits H.budget same sn vn left right

end Classification.General
