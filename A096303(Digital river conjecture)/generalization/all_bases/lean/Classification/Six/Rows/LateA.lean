import Classification.Six.Rows.Calm
import Classification.Six.Unit.Speed

namespace Classification.Six.Rows

variable {h i j x y : Nat} {f : Nat → Nat}

/-- The four prefixes before 2Q are 12, 13, 14, 15 in base six.
    Each pays at least three units of clock cost. -/
private theorem beforeTwo (s : Sort.Scale h f) (start : 8*6^(h-2)≤i)
    (time : j≤2*6^(h-1)) (low : x≤6*h)
    (tag : Tagged 1 3 0 i x) (p : Track 3 0 i x j y) :
    y<6^h ∧ (j=2*6^(h-1) → y≤6*h) := by
  have hh := s.big
  have scale : 6^(h-1)=6*6^(h-2) := by
    rw [← Nat.pow_succ',show (h-2).succ=h-1 by omega]
  obtain ⟨room,_,small,big,_⟩ := Sort.ample s
  have fit := heightFit (h/10)
  have blocks (t : Nat) (ht : t≤3) :
      Block 1 3 0 (8*6^(h-2)+t*6^(h-2)) (6^(h-2)) (0+t*0)
        (Sort.floor h) (Sort.top h) (Sort.floor h) := by
    rw [Nat.mul_zero,Nat.add_zero,← Nat.add_mul]
    have cost : 3≤R.s (8+t) := by
      rw [digEq (8+t) (by omega)]
      unfold dig;omega
    apply translate (by omega : 1≤h-2) _ _
      (longFloor (by unfold Kind;decide : Kind 1 0) (by omega : 2≤h/10)
        (by omega : 2*height (h/10)+1≤h-2) (R.s (8+t)-3))
    · rw [R.s_zero];omega
    intro;omega
  have words := concat (r:=0) (by omega) blocks
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at words
  have cap {t v : Nat} (ht : t≤2*6^(h-1)) (path : Track 3 0 i x t v) : v≤Sort.top h := by
    have := (words start (by omega) (by omega) tag path).1
    omega
  have high := cap time p
  refine ⟨by omega,?_⟩
  suffices bound : ∀ t v, t≤2*6^(h-1) → Track 3 0 i x t v →
      v≤6*h ∨ v+t≤2*6^(h-1) by
    have := bound j y time p;omega
  intro t v stop path
  induction path with
  | start => exact .inl low
  | @step t v z past le upd ih =>
    have := ih (by omega)
    by_cases early : t+1+Sort.top h≤2*6^(h-1)
    · have := cap stop (.step past le upd)
      omega
    have := cap (by omega) past
    have digit : R.s v≤5*(h/5) := R.lowDigits (h/5) v (by change _<6^(h/5);omega)
    have := past.time
    have prefixSum := rightDigits (Nat.dvd_refl (6^(h-1))) (by omega : t-6^(h-1)<6^(h-1))
    rw [Nat.add_sub_of_le (by omega : 6^(h-1)≤t)] at prefixSum
    have comp : R.s (6^(h-1)-1-(t-6^(h-1)))+R.s (t-6^(h-1))=5*(h-1) :=
      R.complement (h-1) _ (by change _<6^(h-1);omega)
    have : R.s (6^(h-1)-1-(t-6^(h-1)))≤5*(h/5) :=
      R.lowDigits (h/5) _ (by change _<6^(h/5);omega)
    omega

/-- Removing 2Q cancels two units in the coefficient and does not
    change the alternating phase pair. -/
private theorem afterTwo (s : Sort.Scale h f) (start : 2*6^(h-1)≤i)
    (time : j≤6^h) (low : x≤6*h) (tag : Tagged 1 3 0 i x)
    (p : Track 3 0 i x j y) :
    y<6^h ∧ (j=6^h → y≤4*6^(h-1)+2*6^(h-8)+4) := by
  let B := 2*6^(h-1)
  have hh := s.big
  have size : 300*(h-1)+600<6^(h-1) := Reverse.growth R _ (by omega)
  have pow : 6^h=6*6^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have gap : 2*6^(h-8)<6^(h-1) := R.double (by omega : h-8<h-1)
  have phaseEq (t v : Nat) (lt : B≤t) : phase 3 0 t v=phase 1 0 (t-B) v := by
    have := power (h-1)
    unfold phase;unfold B at *;omega
  have shifted : Tagged 1 1 0 (i-B) x := by
    unfold Tagged side at tag ⊢
    rw [phaseEq i x start] at tag
    rw [show (i-B)%2=i%2 by unfold B;omega]
    exact tag
  have shiftedPath : Track 1 0 (i-B) x (j-B) y := by
    induction p with
    | start => exact .start
    | @step t v z past le update ih =>
      have before : B≤t := Nat.le_trans start past.time
      have d := Half.splitPrefix (h-1) (by decide : Half.clean 2 4=true)
        (by unfold B;omega : t-B<4*6^(h-1))
      change R.s (B+(t-B))=R.s B+R.s (t-B) at d
      rw [Nat.add_sub_of_le before,show R.s B=2 by unfold B;rw [Half.scaled,R.small 2 (by decide)]] at d
      rw [phaseEq _ _ (by omega : B≤t+1),phaseEq _ _ before,
        show t+1-B=t-B+1 by omega] at update
      rw [show t+1-B=t-B+1 by omega]
      exact .step (ih (by omega)) (by omega) update
  have bound := Unit.speed (by decide) (by omega : 38≤h) (by omega) (by omega) shifted shiftedPath
  unfold B at bound
  omega

theorem lateA {h i j x y : Nat} {f : Nat → Nat} (s : Sort.Scale h f)
    (lo : 2*6^h<9*i) (hi : j≤6^h) (small : x≤6*h)
    (tag : Tagged 1 3 0 i x) (p : Track 3 0 i x j y) :
    y<6^h ∧ (j=6^h → y≤4*6^(h-1)+2*6^(h-8)+4) := by
  have hh := s.big
  have size : 0<6^(h-2) := R.pow_pos _
  have scale : 6^(h-1)=6*6^(h-2) := by rw [← Nat.pow_succ',show (h-2).succ=h-1 by omega]
  have pow : 6^h=6*6^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have start : 8*6^(h-2)≤i := by omega
  by_cases stop : j≤2*6^(h-1)
  · exact ⟨(beforeTwo s start stop small tag p).1,by omega⟩
  by_cases late : 2*6^(h-1)≤i
  · exact afterTwo s late hi small tag p
  obtain ⟨z,l,r⟩ := p.cutAt (by omega : i≤2*6^(h-1)) (by omega)
  have low := (beforeTwo s start (Nat.le_refl _) small tag l).2 rfl
  exact afterTwo s (Nat.le_refl _) hi low (l.tagged tag) r

end Classification.Six.Rows
