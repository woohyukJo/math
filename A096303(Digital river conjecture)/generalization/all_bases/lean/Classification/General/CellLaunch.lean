import Classification.General.Rigidity
import Classification.General.Launch
import Classification.General.WaitChain
import Classification.General.ShiftedPortion

/-!
Launch a signed portion in a cell with independent aligned time and
position prefixes. The coefficient is A+s(B)-s(T). The ordinary case
keeps its phase; a boosted cell can use the unrestricted speed bound.
-/
namespace Classification.General.Launch

open Matched

variable {b h p k B T i start stop I M : Nat} {A C : Int}
  {allow : Int → Prop} {X : Nat → Int}

/-- A signed run without holds, indexed by its original clocks. -/
structure Free (b h : Nat) (A : Int) (allow : Int → Prop)
    (X : Nat → Int) (start stop : Nat) : Prop where
  top : ∀ t, start ≤ t → t ≤ stop → X t < ↑(b^h : Nat)
  tag : ∀ t, start ≤ t → t ≤ stop → Admissible b A allow t (X t)
  steps : ∀ t, start ≤ t → t < stop →
    X (t+1) = Chart.raw b ((b-1)*h) A ⟨t,X t⟩

def localState (X : Nat → Int) (T B i : Nat) := X (T+i) - B

structure Cell (b h p k T B : Nat) : Prop where
  time : b^p ∣ T
  level : (B=0 ∧ k=h) ∨ WaitLevel.Exact b B k
  width : p ≤ k

theorem Cell.aligned (cell : Cell b h p k T B) : b^p ∣ B := by
  rcases cell.level with ⟨rfl,_⟩|exactOrder
  · exact Nat.dvd_zero _
  exact Nat.dvd_trans (Nat.pow_dvd_pow _ cell.width) exactOrder.dvd

theorem Cell.with_prefix (cell : Cell b h p k T B) (hb : 2 ≤ b)
    (run : Free b h A allow X start stop) (lo : start ≤ T+i) (hi : T+i < stop)
    (fit : i < b^p) (pos : 0 ≤ localState X T B i)
    (spread : digits b (B+(localState X T B i).toNat) =
      digits b B + digits b (localState X T B i).toNat) :
    localState X T B (i+1) =
      Chart.positive b (coefficient b A T B) i (localState X T B i).toNat := by
  have move := run.steps _ lo hi
  have st : 0 ≤ X (T+i) := by unfold localState at pos; omega
  simp only [Chart.raw,if_pos st,Chart.positive] at move
  have time := Rigidity.no_carry hb cell.time fit
  have state := spread
  rw [show B+(localState X T B i).toNat = (X (T+i)).toNat by
    unfold localState at *; omega] at state
  rw [time,state] at move
  unfold Chart.positive coefficient localState at *
  rw [← Nat.add_assoc]
  omega

theorem Cell.positive (cell : Cell b h p k T B) (hb : 2 ≤ b)
    (run : Free b h A allow X start stop) (lo : start ≤ T+i) (hi : T+i < stop)
    (fit : i < b^p) (pos : 0 ≤ localState X T B i)
    (low : localState X T B i < ↑(b^p : Nat)) :
    localState X T B (i+1) =
      Chart.positive b (coefficient b A T B) i (localState X T B i).toNat :=
  cell.with_prefix hb run lo hi fit pos
    (Rigidity.no_carry hb cell.aligned (by omega : (localState X T B i).toNat < b^p))

theorem Free.normal (run : Free b h A allow X start stop) (hb : 2 ≤ b)
    (ht : b^p ∣ T) (rot : Rotates (b^p) allow)
    (lo : start ≤ T+i) (hi : T+i ≤ stop) :
    Admissible b (coefficient b A T B) allow i (localState X T B i) := by
  obtain ⟨q,ok,normal⟩ := run.tag _ lo hi
  refine ⟨(2:Int)^T*q,rot _ ht _ ok,?_⟩
  have pow : (↑(2^(T+i):Nat) : Int) = ↑(2^T*2^i:Nat) := congrArg Int.ofNat (Nat.pow_add 2 T i)
  rw [Int.ofNat_mul, Int.natCast_pow, Int.natCast_pow, Int.natCast_pow,
    Int.ofNat_two, Int.mul_comm ((2:Int)^T)] at pow
  simp only [Chart.Normal] at normal ⊢
  rw [← Int.mul_assoc,← pow]
  rw [← normal,Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have paid (u : Nat) : ((b-1:Nat):Int) ∣ ↑(digits b u)-u := by
    apply Int.dvd_of_emod_eq_zero
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.ofNat_emod,← Int.ofNat_emod,
      digits_mod hb]
  rw [show Chart.phase (coefficient b A T B) ⟨i,localState X T B i⟩ -
    Chart.phase A ⟨T+i,X (T+i)⟩ = (↑(digits b B)-B)-(↑(digits b T)-T : Int) by
      simp only [Chart.phase,localState,coefficient]; omega]
  exact Int.dvd_sub (paid B) (paid T)

theorem Cell.restore (cell : Cell b h p k T B) (hb : 2 ≤ b)
    (run : Free b h A allow X start stop) (warm : Warm b k I M C)
    (boost : C ≤ coefficient b A T B) (hI : I < b^p)
    (lo : start ≤ T) (hi : T+b^p ≤ stop) :
    Restore b k I C (localState X T B) := by
  intro j hj ready neg
  have eq := run.steps (T+j) (by omega) (by omega)
  rw [Chart.raw] at eq
  simp only at eq
  unfold Ready at ready
  unfold coefficient at boost
  rcases cell.level with ⟨rfl,rfl⟩ | order
  · simp only [localState, Int.ofNat_zero, Int.sub_zero] at *
    rw [if_neg (by omega : ¬0 ≤ X (T+j)), Chart.negative,Nat.add_assoc,
      Rigidity.no_carry hb cell.time (by omega : j+1 < b^p)] at eq
    rw [digits_zero] at boost
    have := digits_le_value hb (j+1)
    omega
  · let v := (-1-localState X T B j).toNat
    have room := warm.room
    have high := order.lower
    have lower : 0 ≤ X (T+j) := by unfold localState at *; omega
    have top : (X (T+j)).toNat < B := by unfold localState at *; omega
    have comp := order.digits_before hb top (by unfold localState at *; omega)
    rw [show B-1-(X (T+j)).toNat=v by unfold v localState at *; omega] at comp
    rw [if_pos lower,Chart.positive,Rigidity.no_carry hb cell.time (by omega : j < b^p)] at eq
    have := digits_le_value hb j
    unfold v at comp
    unfold localState at *
    rw [← Nat.add_assoc]
    omega

/-- Common data at one cell width. A single cutoff supplies these
conditions for all subsequent powers. -/
structure Kit (b p I M : Nat) (C : Int) (allow : Int → Prop) : Prop where
  base : 11 ≤ b
  width : 6 ≤ p
  initial : 2 ≤ I
  short : I < b^p
  warm : ∀ k ≥ p, Warm b k I M C
  early : EarlyAt b I M C allow p
  rotates : Rotates (b^p) allow
  wait : WaitLevel.Ready b C p

theorem Early.kits (early : Early b C allow) (hb : 11 ≤ b) {p₀ : Nat}
    (rot : ∀ p, p₀ ≤ p → Rotates (b^p) allow) :
    ∃ I M N, ∀ p ≥ N, Kit b p I M C allow := by
  obtain ⟨I,M,k,hi,h⟩ := early
  obtain ⟨l,warm⟩ := eventual_warm (by omega : 2 ≤ b) C I M
  obtain ⟨r,wait⟩ := WaitLevel.eventually_ready (by omega : 3 ≤ b) C
  refine ⟨I,M,6+p₀+I+k+l+r,?_⟩
  intro p hp
  have := pow_grows (by omega : 2 ≤ b) p
  exact ⟨hb,by omega,hi,by omega,fun n hn => warm n (by omega),
    h p (by omega),rot p (by omega),wait.mono (by omega)⟩

def Boost (b : Nat) (C A : Int) : Prop :=
  C ≤ A ∧ (A = C ∨ (Reverse.margin b : Int) ≤ A)

theorem Kit.fast {d : Nat} (kit : Kit b p I M C allow) (cell : Cell b h p k T B)
    (run : Free b h A allow X start stop)
    (hd : 1 ≤ d) (hd' : d < b)
    (spread : ∀ y < d*b^p, digits b (B+y) = digits b B+digits b y)
    (pay : C ≤ coefficient b A T B) (high : (Reverse.margin b : Int) ≤ coefficient b A T B)
    (lo : start ≤ T) (hi : T+b^p ≤ stop) (init : WaitLevel.Close b B k (X T)) :
    ∃ j ≤ d*b^(p-1)+1, ↑(B+d*b^p : Nat) ≤ X (T+j) := by
  have hb := kit.base
  have hb2 : 2 ≤ b := by omega
  have warm := kit.warm k cell.width
  have fix := cell.restore hb2 run warm pay kit.short lo hi
  have first : Ready b k (localState X T B 0) := by
    unfold Ready localState
    rw [Nat.add_zero]
    unfold WaitLevel.Close at init
    omega
  have quick (j) (less : j ≤ d*b^(p-1)) (pos : 0 ≤ localState X T B j)
      (top : localState X T B j < ↑(d*b^p : Nat)) :
      localState X T B j+digits b (localState X T B j).toNat+↑(Reverse.margin b)-digits b j ≤
        localState X T B (j+1) := by
    have hp := kit.width
    have room := Nat.mul_lt_mul_of_pos_right hd' (Nat.pow_pos (n:=p-1) (by omega : 0 < b))
    rw [← Nat.pow_succ',show (p-1).succ=p by omega] at room
    have fit := Nat.lt_of_le_of_lt less room
    rw [cell.with_prefix hb2 run (by omega) (by omega) fit pos (spread _ (by omega)),Chart.positive]
    omega
  obtain ⟨j,limit,hit⟩ := warm.fast hb hd hd' fix kit.width kit.initial first quick
  unfold localState at hit
  exact ⟨j,limit,by omega⟩

/-- The delayed change of grid sometimes starts one clock late. The
clock-one input in that case is already above the pivot. -/
theorem Kit.land (kit : Kit b p I M C allow) (cell : Cell b h p k T B)
    (run : Free b h A allow X start stop) (boost : Boost b C (coefficient b A T B))
    (lo : start ≤ T) (hi : T+b^p ≤ stop)
    (init : WaitLevel.Close b B k (X T) ∨ (B : Int) ≤ X (T+1)) :
    ∃ j ≤ b^p, ↑(B+b^p : Nat) ≤ X (T+j) := by
  have hb := kit.base
  have hb2 : 2 ≤ b := by omega
  have hp := kit.width
  have len := Nat.pow_lt_pow_of_lt hb2 (by omega : p-1 < p)
  have short := kit.short
  have warm := kit.warm k cell.width
  have fix := cell.restore hb2 run warm boost.1 short lo hi
  have initial : ∃ j ≤ 2, 0 ≤ localState X T B j ∧
      (j ≤ 1 ∨ (M : Int) ≤ localState X T B j) := by
    rcases init with ready | one
    · apply warm.repair fix kit.initial
      unfold Ready localState
      rw [Nat.add_zero]
      unfold WaitLevel.Close at ready
      omega
    exact ⟨1,by decide,by unfold localState; omega,.inl (by decide)⟩
  obtain ⟨s,hs,small,ok⟩ := initial
  have step (j) (hj : j < b^p) (pos : 0 ≤ localState X T B j)
      (top : localState X T B j < ↑(b^p : Nat)) :=
    cell.positive hb2 run (by omega : start ≤ T+j) (by omega) hj pos top
  suffices goal : ∃ j ≤ b^p, ↑(b^p : Nat) ≤ localState X T B j by
    obtain ⟨j,last,hit⟩ := goal
    unfold localState at hit
    exact ⟨j,last,by omega⟩
  rcases boost.2 with eq | high
  · rw [eq] at step
    have adm (j) (_ : s ≤ j) (bound : j ≤ I) :
        Admissible b C allow j (localState X T B j) := by
      rw [← eq]
      exact run.normal hb2 cell.time kit.rotates (by omega) (by omega)
    have enough := kit.initial
    obtain ⟨j,_,last,hit⟩ := warm.ordinary hb2 fix kit.early (by omega)
      (by omega) small ok adm (fun j _ => step j)
    exact ⟨j,last,hit⟩
  have cross := Barrier.speed hb (Nat.le_refl _) (by decide : 1 ≤ 1) (by omega) hp hs small
  simp only [Nat.one_mul] at cross
  have run' (j) (_ : s ≤ j) (hj : j ≤ b^(p-1)) (pos : 0 ≤ localState X T B j)
      (top : localState X T B j < ↑(b^p : Nat)) :
      localState X T B j+digits b (localState X T B j).toNat+↑(Reverse.margin b)-digits b j ≤
        localState X T B (j+1) := by
    rw [step _ (by omega) pos top,Chart.positive]
    omega
  obtain ⟨j,_,last,hit,_⟩ := cross run'
  exact ⟨j,by omega,hit⟩

end Classification.General.Launch
