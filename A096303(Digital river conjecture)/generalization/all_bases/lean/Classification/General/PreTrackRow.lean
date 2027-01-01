import Classification.General.Digits

/-! The fresh-deficit bound of MeshTracking §3. At most two rows
can contribute a maximum below a given two-digit height. One word
of length b is enough, including a restart at any intermediate
clock. The initial and final ceiling is 30b. -/
namespace Classification.General.PreTrack

def rowTop (b X : Nat) :=
  max (X+X/b+X%b) (b*(X/b)+X/b+b-3)

def ceiling (b n X : Nat) :=
  max (25*b) (rowTop b X-(b/2+7+(b-1-n)))

def scan (b : Nat) : Nat → Nat × Bool
  | 0 => (30*b,true)
  | n+1 =>
    let old := scan b n
    let next := ceiling b n old.1
    (next,old.2 && decide (next ≤ 30*b))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem scans : (List.range 129).all (fun i => (scan (128+i) (128+i)).2) = true := by
  decide +kernel

variable {b t n X y : Nat}

theorem row_bound (hb : 128 ≤ b) (cap : X ≤ 30*b) (hy : y ≤ X) :
    y+digits b y ≤ rowTop b X := by
  have pos : 0 < b := by omega
  have small : y/b < b := by
    rw [Nat.div_lt_iff_lt_mul pos]
    have := Nat.mul_le_mul_right b hb
    omega
  rw [digits_eq (by omega : 2 ≤ b),digits_small (by omega : 2 ≤ b) _ small]
  have order : y/b ≤ X/b := (Nat.le_div_iff_mul_le pos).mpr
    (Nat.le_trans (Nat.div_mul_le_self _ _) hy)
  unfold rowTop
  have rem := Nat.mod_lt y pos
  have source := Nat.div_add_mod y b
  by_cases same : y/b=X/b
  · have target := Nat.div_add_mod X b
    rw [same] at source
    omega
  have more := Nat.mul_le_mul_left b (by omega : y/b+1 ≤ X/b)
  rw [Nat.mul_succ] at more
  omega

theorem checked (hb : 128 ≤ b) (top : b ≤ 256) (le : n ≤ b) :
    25*b ≤ (scan b n).1 ∧ (scan b n).1 ≤ 30*b := by
  have ok := List.all_eq_true.mp scans (b-128) (List.mem_range.mpr (by omega))
  rw [show 128+(b-128)=b by omega] at ok
  have pass (j : Nat) (hj : n ≤ j) (yes : (scan b j).2=true) : (scan b n).2=true := by
    induction j with
    | zero => rwa [show n=0 by omega]
    | succ j ih =>
      by_cases eq : n=j+1
      · rwa [eq]
      exact ih (by omega) (Bool.and_eq_true_iff.mp yes).1
  have good := pass b le ok
  cases n with
  | zero => simp [scan]; omega
  | succ n =>
    exact ⟨Nat.le_max_left _ _,of_decide_eq_true (Bool.and_eq_true_iff.mp good).2⟩

def bar (b t : Nat) := (scan b (t%b)).1

theorem bar_bounds (hb : 128 ≤ b) (top : b ≤ 256) (t : Nat) :
    25*b ≤ bar b t ∧ bar b t ≤ 30*b :=
  checked hb top (Nat.le_of_lt (Nat.mod_lt _ (by omega)))

theorem bar_next (hb : 128 ≤ b) (top : b ≤ 256) (t : Nat) :
    ceiling b (t%b) (bar b t) ≤ bar b (t+1) := by
  have under := Nat.mod_lt t (by omega : 0 < b)
  rw [bar,bar,← Nat.mod_add_mod t b 1]
  by_cases same : t%b+1=b
  · rw [same,Nat.mod_self,scan]
    exact (checked hb top (show t%b+1 ≤ b by omega)).2
  rw [Nat.mod_eq_of_lt (by omega : t%b+1 < b)]
  exact Nat.le_refl _

end Classification.General.PreTrack
