import Classification.General.PreShortPrice

/-!
The required consequences of LastReset (6) use an absolute clock cap.
For q = 6 the strong inequality is applied after the reset, on the
remaining clocks only. The translated target is a full power in both
comparisons.
-/
namespace Classification.General.PreShort

open PreDelay Matched

variable {b k l g q K u w m lo hi : Nat} {d A p : Int} {allow : Int → Prop}
    {x : Nat → Nat}

/-- An ordinary comparison at the stated price cannot make its first
crossing between the two cut clocks with this entry allowance. -/
def Exclude (b l g q : Nat) (allow : Int → Prop) (m w u v : Nat) : Prop :=
  ∀ {lo hi : Nat} {x : Nat → Nat} {p : Int}, lo < hi →
    u*b^(l-1) ≤ lo → hi ≤ v*b^(l-1) → hi ≤ b^l → x lo ≤ w*b^l →
    BeforeTop b (↑g+q) (m*b^l) lo hi x → allow p → PortionPhase b (↑g+q) lo hi x p →
      x hi < m*b^l

theorem lift (hb : 2 ≤ b) (hm : 1 ≤ m) (cap : m ≤ b) (lt : lo < hi) (stop : hi ≤ b^l)
    (top : BeforeTop b A (m*b^l) lo hi x) (phase : PortionPhase b A lo hi x p)
    (hit : m*b^l ≤ x hi) :
    let Y := (b-m)*b^l
    let y := fun t => Y+x t
    PortionHit b (A-↑(b-m : Nat)) (b^(l+1)) lo hi y (b^(l+1)-hi) (y hi-b^(l+1)) ∧
      PortionPhase b (A-↑(b-m : Nat)) lo hi y p := by
  let Y := (b-m)*b^l
  have width : Y+m*b^l = b^(l+1) := by
    unfold Y
    rw [← Nat.add_mul,Nat.sub_add_cancel cap,Nat.pow_succ']
  have safe (t : Nat) (hl : lo ≤ t) (hu : t < hi) : Y+x t < b^(l+1) := by
    have := top.below t hl hu
    omega
  obtain ⟨path,tag⟩ := WidePrice.add_head hb top.portion phase safe (b-m) rfl (by omega)
  have large : b^l < b^(l+1) := Nat.pow_lt_pow_succ hb
  refine ⟨⟨lt,path,safe,by omega,?_⟩,tag⟩
  change Y+x hi = b^(l+1)+(Y+x hi-b^(l+1))
  omega

/-- In the weak estimate it suffices to round the clock cutoff down
to an integer number of cells. The entry allowance is rounded up. -/
theorem Input.exclude (src : Input b g K d allow) (hq : q ≤ 9)
    (hu : 0 < u) (gap : 12*u < 11*(b-(9+w))) :
    ∃ N, ∀ l ≥ N, Exclude b l g q allow (b-9) w 0 u := by
  have hb := src.base
  obtain ⟨M,out⟩ := src.weak hq hu gap
  refine ⟨M+1,?_⟩
  rintro (_|k) hk
  · omega
  intro lo hi x p lt _ last stop init top ok phase
  apply Nat.lt_of_not_ge
  intro hit
  obtain ⟨move,tag⟩ := lift (by omega : 2 ≤ b) (by omega : 1 ≤ b-9)
    (by omega) lt stop top phase hit
  rw [show b-(b-9)=9 by omega] at move tag
  apply out k (by omega) move ok tag (by rw [Nat.zero_mul]; omega) last
  rw [Nat.add_mul]
  exact Nat.add_le_add_left init _

theorem Input.after6 (src : Input b g K d allow) :
    ∃ N, ∀ l ≥ N, Exclude b l g 6 allow (low07 b) 1 (clock54 b) b := by
  have hb := src.base
  obtain ⟨M,out⟩ := src.strong
  refine ⟨M+2,?_⟩
  intro l hl
  obtain ⟨k,e⟩ := Nat.le.dest (by omega : 2 ≤ l)
  rw [Nat.add_comm] at e
  subst l
  intro lo hi x p lt start _ stop init top ok phase
  apply Nat.lt_of_not_ge
  intro hit
  have hm : 1 ≤ low07 b ∧ low07 b ≤ b := by unfold low07; omega
  obtain ⟨move,tag⟩ := lift (by omega : 2 ≤ b) hm.1 hm.2 lt stop top phase hit
  let Y := (b-low07 b)*b^(k+2)
  let y := fun t => Y+x t
  have hit' : PortionHit b ((g : Int)+6-↑(b-low07 b : Nat)) (b^(3+k)) lo hi y
      (b^(k+2+1)-hi) (y hi-b^(k+2+1)) := by
    rw [show 3+k=k+2+1 by omega]
    exact move
  have time : clock54 b*b*b^k ≤ lo := by
    rw [Nat.mul_assoc,← Nat.pow_succ']
    exact start
  have height : record b k lo hi y (clock54 b*b) ≤ (b-low07 b+1)*b^2*b^k := by
    rw [record,hit'.record_start time,Nat.mul_assoc (b-low07 b+1),← Nat.pow_add,
      Nat.add_comm 2,Nat.succ_mul]
    unfold y Y
    rw [Nat.one_mul] at init
    omega
  have bound := out k (by omega) hit' ok tag height
  have limit : hi ≤ b^2*b^k := by rw [← Nat.pow_add,Nat.add_comm 2]; exact stop
  rw [record,hit'.record_end limit,Nat.sub_mul,Nat.one_mul,← Nat.pow_add] at bound
  have := Nat.pow_pos (by omega : 0 < b) (n := 3+k)
  have := Nat.pow_pos (by omega : 0 < b) (n := k)
  omega

end Classification.General.PreShort
