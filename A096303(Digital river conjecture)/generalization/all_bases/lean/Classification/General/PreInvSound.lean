import Classification.General.PreInvBatch
import Classification.General.PeakMachine

/-!
The inverse filter only needs to retain actual deficits. A prefix of
length 80b from a permitted coefficient stays in four digits. Its
digit sum has a fixed residue modulo b-1 and at most five possible
representatives. This gives a uniform bound on the preimage search.
-/
namespace Classification.General.PreInv

variable {r : Obstruction.Row} {b x ell p a i j m n z y d : Nat}
    {v : Nat → Nat} {xs : List Nat}

theorem low_bound (hb : 128 ≤ r.b) : PreTail.low r+3 ≤ r.b-1 := by
  have bound (ys : List Nat) (u : Nat) (start : 2*u < r.b-1) :
      2*ys.foldl (fun w t => if 2*t < r.b-1 then max w t else w) u < r.b-1 := by
    induction ys generalizing u with
    | nil => exact start
    | cons t rest ih =>
      rw [List.foldl_cons]
      apply ih
      split <;> omega
  have small : 2*PreTail.low r < r.b-1 := bound _ _ (by omega)
  omega

theorem short (hb : 128 ≤ b) (le : j ≤ 80*b) : j < b^2 := by
  have h := Nat.mul_lt_mul_of_pos_right (by omega : 80 < b) (by omega : 0 < b)
  rw [Nat.pow_two]
  omega

theorem four_digits (hb : 128 ≤ b) (limit : j ≤ 80*b)
    (price : a ≤ b-1) (start : v 0+digits b (v 0)+1 ≤ b-1+a)
    (step : ∀ m < 80*b, v (m+1)+digits b (v (m+1)) = v m+(b-1)+a+digits b (m+1)) :
    v j < b^4 := by
  have base : 2 ≤ b := by omega
  have size (m) (hi : m ≤ j) : v m ≤ b*(4*(m+1)) := by
    induction m with
    | zero =>
      rw [Nat.zero_add,Nat.mul_one,Nat.mul_comm]
      omega
    | succ m ih =>
      have prev := ih (by omega)
      have bound := digits_power_bound base (short hb (by omega : m+1 ≤ 80*b))
      have eq := step m (by omega)
      rw [show 4*(m+1+1)=4*(m+1)+4 by omega,Nat.mul_add b _ 4,Nat.mul_comm b 4]
      omega
  have room : 4*(j+1) < b^3 := by
    have mb := Nat.mul_le_mul hb hb
    have extra := Nat.mul_lt_mul_of_pos_right (by omega : 324 < b*b) (by omega : 0 < b)
    rw [Nat.pow_succ b 2,Nat.pow_two]
    omega
  rw [Nat.pow_succ' (n:=3)]
  exact Nat.lt_of_le_of_lt (size j (Nat.le_refl _)) (Nat.mul_lt_mul_of_pos_left room (by omega))

theorem residue_eq (hb : 128 ≤ b)
    (eq : (z+phase b x ell p j)%(b-1)=(a-1+j)%(b-1)) :
    z%(b-1) = residue b x ell p a j := by
  let u := phase b x ell p j
  have less : u < b-1 := Nat.mod_lt _ (by omega)
  change (z+u)%(b-1)=_ at eq
  rw [residue,show a-1+j+(b-1)-phase b x ell p j=a-1+j+(b-1-u) by unfold u at *; omega,
    ← Nat.mod_add_mod,← eq,Nat.mod_add_mod,show z+u+(b-1-u)=z+(b-1) by omega,
    Nat.add_mod_right]

theorem initial_mem (hb : 128 ≤ b) (price : a ≤ b-1)
    (eq : (z+phase b x ell p 0)%(b-1)=(a-1+0)%(b-1))
    (bound : z+digits b z+1 ≤ b-1+a) (fit : z < b^4) :
    z ∈ initial b x ell p a := by
  have lo := residue_eq hb eq
  have low := (Nat.div_lt_iff_lt_mul (by omega : 0 < b-1)).mpr
    (by omega : z < 2*(b-1))
  have raw := Nat.mod_add_div z (b-1)
  rw [initial,List.mem_filter,decide_eq_true_eq]
  refine ⟨?_,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    generalize z/(b-1)=k at low raw
    by_cases zero : k=0
    · rw [zero,Nat.mul_zero,Nat.add_zero] at raw
      exact .inl (raw.symm.trans lo)
    rw [show k=1 by omega,Nat.mul_one,lo] at raw
    exact .inr raw.symm
  have sum : sum4 b z = digits b z := PeakWord.sum4_eq (by omega) fit
  rwa [sum]

theorem preimage_mem (hb : 128 ≤ b) (fit : z < b^4)
    (eq : z%(b-1)=d) (step : z+digits b z=y) :
    z ∈ preimages b d y := by
  have base : 2 ≤ b := by omega
  have bound := digits_power_bound base fit
  have small := (Nat.div_lt_iff_lt_mul (by omega : 0 < b-1)).mpr
    (by omega : digits b z < 5*(b-1))
  have split := Nat.mod_add_div (digits b z) (b-1)
  rw [digits_mod base,eq] at split
  apply List.mem_filterMap.mpr
  refine ⟨digits b z/(b-1),List.mem_range.mpr small,?_⟩
  have sum : sum4 b z = digits b z := PeakWord.sum4_eq base fit
  simp only [split,show y-digits b z=z by omega,sum,step,if_pos]

theorem step_mem (hb : 128 ≤ b) (index : j < b^2)
    (prior : y ∈ xs) (fit : z < b^4)
    (eq : (z+phase b x ell p j)%(b-1)=(a-1+j)%(b-1))
    (move : z+digits b z=y+(b-1)+a+digits b j) :
    z ∈ step b x ell p a j xs := by
  have size := Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 2 ≤ 4)
  have sum : sum4 b j = digits b j := PeakWord.sum4_eq (by omega) (Nat.lt_of_lt_of_le index size)
  simp only [step,sum]
  exact List.mem_flatMap.mpr ⟨y,prior,preimage_mem hb fit (residue_eq hb eq) (by omega)⟩

theorem keep (hb : 128 ≤ b) (price : a ≤ b-1)
    (res : ∀ k ≤ 80*b, (v k+phase b x ell p k)%(b-1)=(a-1+k)%(b-1))
    (start : v 0+digits b (v 0)+1 ≤ b-1+a)
    (move : ∀ k < 80*b, v (k+1)+digits b (v (k+1))=v k+(b-1)+a+digits b (k+1))
    (mem : v j ∈ xs) (limit : j+n ≤ 80*b) :
    survives b x ell p a n j xs = true := by
  induction n generalizing j xs with
  | zero =>
    rw [survives,List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem mem)]
    rfl
  | succ n ih =>
    rw [survives,List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem mem),if_neg (by decide : ¬ false=true)]
    split
    · rfl
    exact ih (step_mem hb (short hb (by omega)) mem
      (four_digits hb (by omega) price start move) (res _ (by omega)) (move _ (by omega)))
      (by omega)

theorem inverse_ok (hb : 128 ≤ r.b) (price : a ≤ r.b-1)
    (h : PreTail.Inverse r a p (80*r.b)) :
    survives r.b r.x r.ell p a (80*r.b) 0 (initial r.b r.x r.ell p a) = true := by
  obtain ⟨w,res,start,move⟩ := h
  apply keep (v:=w) hb price res start move _ (by omega)
  exact initial_mem hb price (res 0 (Nat.zero_le _)) start
    (four_digits (v:=w) hb (Nat.zero_le _) price start move)

theorem lifetime (hb : 128 ≤ r.b) (price : a ≤ r.b-1)
    (h : PreTail.Supported r i a) : supported r.b r.x r.ell r.groups i a = true := by
  apply List.all_eq_true.mpr
  intro p listed
  split
  · rename_i tag
    exact inverse_ok hb price (h p ⟨List.mem_range.mp listed,tag⟩)
  rfl

end Classification.General.PreInv
