import Classification.General.PreMark
import Classification.General.PreZeroPhase

/-! The largest low representative of the stable doubling cycle.
The least representative must be low, and repeated doubling without
a high phase would make return impossible. -/
namespace Classification.General.PreHigh

variable {r : Obstruction.Row} {t i a : Nat} {p x : Int}

def value (r : Obstruction.Row) (i : Nat) := 2^i*r.x%(r.b-1)

private theorem folded {b y : Nat} (xs : List Nat) (a : Nat)
    (ok : y ≤ a ∨ y ∈ xs ∧ 2*y < b-1) :
    y ≤ xs.foldl (fun m d => if 2*d < b-1 then max m d else m) a := by
  induction xs generalizing a with
  | nil => simpa only [List.not_mem_nil,false_and,or_false] using ok
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    rcases ok with prev|⟨mem,small⟩
    · left; split <;> omega
    rcases List.mem_cons.mp mem with eq|later
    · subst x
      exact .inl (by rw [if_pos small]; omega)
    exact .inr ⟨later,small⟩

theorem low_ge (hr : r ∈ Obstruction.rows) (low : 2*value r i < r.b-1) :
    value r i ≤ PreTail.low r := by
  apply folded
  have period := Obstruction.row_period hr
  have pick := List.mem_range.mpr (Nat.mod_lt i period.pos)
  exact .inr ⟨List.mem_map.mpr ⟨_,pick,by
    rw [PreTail.phase_zero hr,return_mod period.hit]
    rfl⟩,low⟩

theorem quarter (hr : r ∈ Obstruction.rows) : r.b-1 ≤ 4*PreTail.low r := by
  have meta := Obstruction.row_metadata hr
  simp only [Obstruction.Row.metadata,Bool.and_eq_true,decide_eq_true_eq] at meta
  obtain ⟨⟨⟨⟨⟨⟨_,_,pos,less,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := meta
  obtain ⟨two,ret,least⟩ := Obstruction.row_cycle hr
  have first : 2*r.x < r.b-1 := by
    have key := least 1 (Nat.le_refl _) two
    rw [Nat.pow_one] at key
    apply Nat.lt_of_not_ge
    intro high
    rw [Nat.mod_eq_sub_mod high,Nat.mod_eq_of_lt (by omega)] at key
    omega
  apply Nat.le_of_not_gt
  intro short
  have low (j : Nat) : value r j = 2^j*r.x ∧ 2*value r j < r.b-1 := by
    induction j with
    | zero =>
      simp only [value,Nat.pow_zero,Nat.one_mul,Nat.mod_eq_of_lt less,first,and_self]
    | succ j ih =>
      have bound := low_ge hr ih.2
      have next : 2^(j+1)*r.x=2*value r j := by rw [ih.1,Nat.pow_succ',Nat.mul_assoc]
      have eq : value r (j+1) = 2*value r j := by
        unfold value
        rw [next,Nat.mod_eq_of_lt ih.2]
        rfl
      exact ⟨eq.trans next.symm,by rw [eq]; omega⟩
  have endpt : r.x=2^r.ell*r.x := ret.symm.trans (low r.ell).1
  have power := pow_grows (Nat.le_refl 2) r.ell
  have growth := Nat.mul_le_mul_right r.x (by omega : 2 ≤ 2^r.ell)
  omega

/-- Only two properties of the largest low representative enter the
barrier. They can also be proved directly on an arbitrary cycle. -/
structure Ceiling (r : Obstruction.Row) (L : Nat) : Prop where
  quarter : r.b-1 ≤ 4*L
  top : ∀ i, 2*value r i < r.b-1 → value r i ≤ L

theorem checked_ceiling (hr : r ∈ Obstruction.rows) : Ceiling r (PreTail.low r) :=
  ⟨quarter hr, fun _ => low_ge hr⟩

theorem no_middle {L : Nat} (hr : Ceiling r L) (price : L+3 ≤ a)
    (ok : Matched.Group r i p) (tag : Chart.Normal r.b a ⟨t,x⟩ p)
    {z : Nat} (big : a ≤ z+2) (small : 2*z < r.b-1)
    (res : PreTail.residue r.b a t x = z) : False := by
  obtain ⟨j,_,rfl⟩ := ok
  have equality := PreTail.normal_iff.mp tag
  rw [res] at equality
  have eq : value r (t+j)=z := Int.ofNat_inj.mp equality.symm
  have := hr.top (t+j) (by rwa [eq])
  omega

end Classification.General.PreHigh
