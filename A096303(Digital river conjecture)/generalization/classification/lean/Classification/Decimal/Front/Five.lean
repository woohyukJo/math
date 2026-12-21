import Classification.Decimal.Front.Quiet

namespace Classification.Decimal.GateBound
open Clock Envelope

def SmallFive (h : Nat) :=
  Delay 5 0 (61*10^(h-4)) (9*10^(h-1)) (2*10^(h-1)+10^(h-8))

variable {h u i j k r : Nat} {w z : Int}

/-- Before the end of the block, subtracting Q from the row index
    removes exactly one digit unit. -/
private theorem rowFive {m t : Nat} (lo : 10^m≤t) (hi : t<10*10^m) :
    D.s t=D.s (t-10^m)+1 := by
  let q := t/10^m
  let v := t%10^m
  have pos : 0<10^m := D.pow_pos _
  have a : q<10 := (Nat.div_lt_iff_lt_mul pos).mpr hi
  have b : v<10^m := Nat.mod_lt _ pos
  have eq : q*10^m+v=t := by unfold q v;rw [Nat.mul_comm,Nat.div_add_mod]
  have nz : 0<q := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e,Nat.zero_mul] at eq;omega
  have eq' : (q-1)*10^m+v=t-10^m := by
    rw [Nat.sub_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_left (10^m) nz
    omega
  have f : D.s (q*10^m+v)=D.s q+D.s v := D.prefixSum q m v b
  have g : D.s ((q-1)*10^m+v)=D.s (q-1)+D.s v := D.prefixSum _ m v b
  rw [eq,D.small q a] at f
  rw [eq',D.small (q-1) (by change _<10;omega)] at g
  omega

private def Segment (h j : Nat) (z : Int) :=
  ∃ t x, x≤61*10^(h-4) ∧ Tagged 5 0 t x ∧
    Track 5 0 t x (j-10^(h-1)) (z.toNat-10^(h-1))

private theorem startSegment (s : Scene h 3 u) (p : Run D h 5 u j k z)
    (lo : 10^(h-1)≤j) (top : 10^(h-1)≤z.toNat)
    (small : z.toNat≤10^(h-1)+61*10^(h-4)) : Segment h j z := by
  have : 0<10^(h-1) := D.pow_pos _
  have tag := runTag s p (by omega)
  refine ⟨j-10^(h-1),z.toNat-10^(h-1),by omega,?_,.start⟩
  unfold Tagged Envelope.phase at tag ⊢
  omega

private theorem nextSegment (lo : 10^(h-1)≤j) (hi : j<10*10^(h-1))
    (top : 10^(h-1)≤z.toNat) (next : 10^(h-1)≤(trial D h 5 j z).toNat)
    (old : Segment h j z) : Segment h (j+1) (trial D h 5 j z) := by
  let Q := 10^(h-1)
  let y := trial D h 5 j z
  have pos : 0<Q := D.pow_pos _
  change Q≤z.toNat at top
  change Q≤y.toNat at next
  have eq : y=z+D.s z.toNat+(5:Nat)-D.s j := by
    unfold y;rw [trial,if_pos (by omega)]
  have split := rowFive lo hi
  have b := D.subadd Q (z.toNat-Q)
  rw [Nat.add_sub_of_le top,show D.s Q=1 from D.powSum _] at b
  obtain ⟨t,x,small,tag,p⟩ := old
  refine ⟨t,x,small,tag,?_⟩
  change Track 5 0 t x (j+1-Q) (y.toNat-Q)
  change Q≤j at lo
  rw [show j+1-Q=j-Q+1 by omega]
  change D.s j=D.s (j-Q)+1 at split
  apply Track.step p
  · change y.toNat-Q+D.s (j-Q)+0≤z.toNat-Q+D.s (z.toNat-Q)+5
    omega
  have := residue z.toNat
  have := residue j
  change Envelope.phase 5 0 (j-Q+1) (y.toNat-Q)=2*Envelope.phase 5 0 (j-Q) (z.toNat-Q)%9
  unfold Envelope.phase;omega

private theorem trialCap (s : Scene h 3 u) (p : Run D h 5 u j k z) :
    (trial D h 5 j z).toNat≤z.toNat+9*h+5 := by
  have big : 0<10^h := D.pow_pos _
  have b : z<((10^h:Nat):Int) := runHigh D (fits D s.setup) p
  have : D.s z.toNat≤9*h := D.lowDigits h _ (by change _<10^h;omega)
  unfold trial
  split
  · omega
  change (z+(9*h:Nat)+(5:Nat)-D.s (-1-z).toNat-D.s (j+1)).toNat≤_
  omega

/-- For a later run start a new segment whenever the position rises
    across Q. A repeat itself resets strictly below Q. -/
private theorem segmentOf (s : Scene h 3 u) (path : Run D h 5 u i r w)
    (lo : 10^(h-1)≤i) (cap : w≤((10^(h-1)+61*10^(h-4):Nat):Int))
    (p : Run D h 5 u j k z) (order : i+r≤j+k) (hi : j<10*10^(h-1))
    (top : 10^(h-1)≤z.toNat) : Segment h j z := by
  have hh := s.height
  have fit : 300*(h-4)+600<10^(h-4) := Reverse.growth D _ (by omega)
  have big : 300*(h-1)+600<10^(h-1) := Reverse.growth D _ (by omega)
  induction p with
  | init => omega
  | @repeatRow t n y past ok high _ =>
    have b : trial D h 5 t y-(10^h:Nat)<((9*h+5:Nat):Int) :=
      (repeatSmall D (fits D s.setup) ok high).2.2.1
    change 10^(h-1)≤(trial D h 5 t y-(10^h:Nat)).toNat at top
    omega
  | @advance t n y past ok small ih =>
    rcases Nat.eq_or_lt_of_le order with eq|lt
    · obtain ⟨e,_,f⟩ := runUnique path (.advance past ok small) eq
      exact startSegment s (.advance past ok small) (by omega) top (by omega)
    have le : i+r≤t+n := by omega
    have := runOrder path past le
    by_cases high : 10^(h-1)≤y.toNat
    · exact nextSegment (by omega) (by omega) high top (ih le (by omega) high)
    have := trialCap s past
    exact startSegment s (.advance past ok small) (by omega) top (by omega)

theorem afterSmall {h u i r : Nat} {w : Int} (s : Scene h 3 u) (wait : SmallFive h)
    (path : Run D h 5 u i r w) (lo : 10^(h-1)≤i) (hi : i<3*10^(h-1))
    (cap : w≤((10^(h-1)+61*10^(h-4):Nat):Int)) : Quiet h 3 3 u := by
  intro j start cut rep
  obtain ⟨k,z,p,high⟩ := rep
  have hh := s.height
  have pow : 10^h=10*10^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have big : 300*(h-1)+600<10^(h-1) := Reverse.growth D _ (by omega)
  have small : 10^(h-8)≤10^(h-1) := D.pow_mono (by omega : h-8≤h-1)
  have last : late h 3=3*10^(h-1)+10^(h-8) := by
    rw [late,Nat.succ_mul,Nat.mul_assoc,← Nat.pow_add,show 7+(h-8)=h-1 by omega]
  have order : i+r≤j+k := by
    by_cases b : j+k≤i+r
    · have := runOrder p path b
      omega
    omega
  have lim : j<10*10^(h-1) := by omega
  change ((10^h:Nat):Int)≤trial D h 5 j z at high
  have := trialCap s p
  have top : 10^(h-1)≤z.toNat := by omega
  have next : 10^(h-1)≤(trial D h 5 j z).toNat := by omega
  have old := segmentOf s path lo cap p order lim top
  obtain ⟨t,x,sz,tag,q⟩ := nextSegment (by omega) lim top next old
  have := wait (by omega) sz tag q
  omega

end Classification.Decimal.GateBound
