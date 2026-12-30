import Classification.General.OrderedCharge

/-!
Executable certificate for OrderedCharge. Enumerate signed row moves
1−M,...,T. For each row move there are at most two possible destination
digits. At residue zero both 0 and b−1 must be tested.
-/

namespace Classification.General.OrderedCharge

open Mass

def target (b d w : Nat) (l : Int) :=
  (((d : Int)+1+w-l) % ↑(b-1)).toNat

def edgeCheck (b : Nat) (D : Data) (d w v : Nat) (l : Int) : Bool :=
  decide (Quote (weight b) (l*D.S + D.H (double b d) v - D.H d w).toNat D.S
    ((D.p : Int)+w-jump b w v l))

def moveCheck (b : Nat) (D : Data) (d w t : Nat) : Bool :=
  let l := (t : Int)+1-D.M
  let v := target b d w l
  edgeCheck b D d w v l && (v != 0 || edgeCheck b D d w (b-1) l)

def digitCheck (b : Nat) (D : Data) (d w : Nat) : Bool :=
  decide (D.H d w ≤ D.M*D.S) && (List.range (D.M+D.T)).all (moveCheck b D d w)

def phaseCheck (b : Nat) (D : Data) (d : Nat) : Bool :=
  (List.range b).all (digitCheck b D d)

def check (r : Obstruction.Row) (D : Data) (j : Nat) : Bool :=
  decide (11 ≤ r.b ∧ D.p ≤ r.b/2 ∧ 0 < D.S ∧ 1 ≤ D.M ∧ D.M ≤ 9 ∧
    D.T = if D.M ≤ 5 then 4 else 5) &&
  decide (r.b^2*(r.b-1)^j + errorNum r.b D.A*r.b^j ≤ r.b^2*r.b^j) &&
  (List.range r.ell).all (fun t => phaseCheck r.b D (2^t*r.x % (r.b-1)))

variable {r : Obstruction.Row} {D : Data} {b d w v j g : Nat} {l c : Int}

theorem target_eq (hb : 2 ≤ b) (phase : (jump b w v l-1) % ↑(b-1) = (d : Int)) :
    target b d w l = v % (b-1) := by
  have div : ((b-1 : Nat) : Int) ∣ (jump b w v l-1) - d := by
    apply Int.dvd_of_emod_eq_zero
    rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← phase, Int.emod_emod]
  have eq : (v : Int)-((d : Int)+1+w-l) =
      (jump b w v l-1-d) - ↑(b-1 : Nat)*l := by
    rw [jump, Int.ofNat_sub (by omega : 1 ≤ b), Int.sub_mul]
    simp only [Int.ofNat_one, Int.one_mul]
    omega
  have residue : (v : Int) % ↑(b-1) = ((d : Int)+1+w-l) % ↑(b-1) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.emod_eq_zero_of_dvd (eq.symm ▸ Int.dvd_sub div (Int.dvd_mul_right _ _)))
  rw [target, ← residue, ← Int.ofNat_emod, Int.toNat_ofNat]

theorem digit_sound (hb : 2 ≤ b) (tested : digitCheck b D d w = true)
    (hv : v < b) (lo : -(D.M : Int) < l) (hi : l ≤ D.T)
    (phase : (jump b w v l-1) % ↑(b-1) = (d : Int)) : Edge b D d w v l := by
  let t := (l+D.M-1).toNat
  have index : t < D.M+D.T := by unfold t; omega
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp tested).2 _ (List.mem_range.mpr index)
  unfold Edge
  simp only [moveCheck, show (t : Int)+1-D.M = l by unfold t; omega,
    target_eq hb phase, Bool.and_eq_true] at ok
  by_cases le : v < b-1
  · rw [Nat.mod_eq_of_lt le] at ok
    exact of_decide_eq_true ok.1
  · have eq : v = b-1 := by omega
    rw [eq, Nat.mod_self] at ok
    rw [eq]
    have second : edgeCheck b D d w (b-1) l = true := by simpa using ok.2
    exact of_decide_eq_true second

theorem check_sound (ok : check r D j = true) :
    Certificate r.b (cycle r) D ∧ Threshold r.b D.A j := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hb, hp, units, lo, hi, ht⟩, bound⟩, all⟩ := ok
  have one (d : Nat) (hd : cycle r d) (w : Nat) (hw : w < r.b) :
      digitCheck r.b D d w = true := by
    obtain ⟨t, tlt, rfl⟩ := hd
    exact List.all_eq_true.mp (List.all_eq_true.mp all _ (List.mem_range.mpr tlt))
      w (List.mem_range.mpr hw)
  refine ⟨⟨hb, hp, units, ⟨lo, hi⟩, ht, ?_, ?_⟩, bound⟩
  · exact fun d hd w hw => of_decide_eq_true (Bool.and_eq_true_iff.mp (one d hd w hw)).1
  · exact fun d hd w hw _ hv _ lo hi phase =>
      digit_sound (by omega) (one d hd w hw) hv lo hi phase

theorem checked_lower (hr : r ∈ Obstruction.rows) (ok : check r D j = true)
    (line : LinePortion.Realizes r.b c 1 (Matched.Group r g)) :
    (D.p : Int)-j+1 ≤ c :=
  (check_sound ok).1.coefficient hr (check_sound ok).2 line

end Classification.General.OrderedCharge
