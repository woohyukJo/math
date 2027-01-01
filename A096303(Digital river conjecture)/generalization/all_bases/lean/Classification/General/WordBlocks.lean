import Classification.General.WordTranslate

/-! The checked left, middle and right cells tile an entire word.
The first and last cells use the phase spacing gcd(ℓ,b⁴). Interior
cells stay in the possibly larger class for gcd(ℓ,b³). -/
namespace Classification.General.LowerWord
open ExitEval

variable {J : Job} {i k j : Nat}

def atIndex (J : Job) (i t : Nat) := (t+i)%J.ell

def startAt (J : Job) (i : Nat) := point J 0 (J.initial (i%J.ell))
def atCut (J : Job) (i : Nat) := J.deficit (atIndex J i (J.b^4-J.b^3))
def endAt (J : Job) (i : Nat) := point J (J.b^4) (J.initial (atIndex J i (J.b^4)))

theorem spacing (mem : J ∈ roster) :
    0 < J.ell ∧ J.groups ∣ J.ell ∧ J.groups ∣ J.b^4 ∧
    J.stride ∣ J.groups ∧ J.stride ∣ J.b^3 := by
  have sh := of_decide_eq_true (shape_ok mem)
  have G := sh.2.2.2.2.1
  have g := sh.2.2.2.2.2.1
  exact ⟨sh.2.2.1,G.symm ▸ Nat.gcd_dvd_left _ _,G.symm ▸ Nat.gcd_dvd_right _ _,
    sh.2.2.2.2.2.2.2.2.1,g.symm ▸ Nat.gcd_dvd_right _ _⟩

theorem stride_at (mem : J ∈ roster) (start : i%J.groups = J.g) (j : Nat) :
    atIndex J i (j*J.b^3)%J.stride = J.g%J.stride := by
  obtain ⟨_,full,_,div,short⟩ := spacing mem
  rw [atIndex,Nat.mod_mod_of_dvd _ (Nat.dvd_trans div full),← Nat.mod_add_mod,
    Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd short j),Nat.zero_add,
    ← start,Nat.mod_mod_of_dvd _ div]

theorem at_phase (test : check J = true) (inside : k < J.ell) :
    atPhase J k = true := List.all_eq_true.mp test k (List.mem_range.mpr inside)

theorem index_move (J : Job) (i t : Nat) :
    index J (atIndex J i t) = atIndex J i (t+J.b^3) := by
  rw [index,atIndex,atIndex,Nat.mod_add_mod,show t+i+J.b^3=t+J.b^3+i by omega]

theorem width (J : Job) : J.b*J.b^3 = J.b^4 := (Nat.pow_succ' (n:=3)).symm

theorem left (mem : J ∈ roster) (test : check J = true) (start : i%J.groups=J.g) :
    Chain J (J.b^5) 0 (1*J.b^3) (startAt J i)
      (point J (1*J.b^3) (J.offset (atIndex J i (1*J.b^3)))) := by
  have hb := base mem
  obtain ⟨positive,full,_⟩ := spacing mem
  have code := at_phase test (Nat.mod_lt i positive)
  rw [atPhase,if_pos (by rw [Nat.mod_mod_of_dvd _ full,start] : i%J.ell%J.groups=J.g)] at code
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp code).1).1
  unfold firstCell at ok
  have room := Nat.pow_le_pow_right (by omega : 0 < J.b) (by decide : 3 ≤ 4)
  have p := accepted mem (Nat.le_refl _) (by rwa [Nat.zero_add] : 0+J.b^3 ≤ J.b^4) ok
  rw [Nat.zero_add,index,Nat.mod_add_mod,Nat.add_comm i] at p
  rw [Nat.one_mul]
  exact p

theorem point_shift (J : Job) (d t : Nat) (z : Int) :
    point J t z - d = point J (t+d) z := by
  unfold point
  omega

theorem point_room {J : Job} {d t : Nat} {z : Int}
    (fit : d+t+J.b^3 ≤ J.b^4) (ok : z ≤ ↑J.allowance)
    (le : J.clearance+J.allowance < J.b^3) : d ≤ point J t z := by
  unfold point
  omega

theorem interior (mem : J ∈ roster) (test : check J = true) (start : i%J.groups=J.g)
    (low : 1 ≤ j) (high : j+2 ≤ J.b) :
    Chain J (J.b^5) (j*J.b^3) ((j+1)*J.b^3)
      (point J (j*J.b^3) (J.offset (atIndex J i (j*J.b^3))))
      (point J ((j+1)*J.b^3) (J.offset (atIndex J i ((j+1)*J.b^3)))) := by
  let k := atIndex J i (j*J.b^3)
  let d := (j-1)*J.b^3
  have hb := base mem
  have positive := (spacing mem).1
  have idx := stride_at mem start j
  have inside : k < J.ell := Nat.mod_lt _ positive
  have code := at_phase test inside
  rw [atPhase,if_pos idx] at code
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp code).1).2
  have more : index J k = atIndex J i ((j+1)*J.b^3) := by
    rw [Nat.succ_mul]
    exact index_move J i _
  have allowed := (middle_bounds mem inside idx).2.2.1
  have finish : J.offset (atIndex J i ((j+1)*J.b^3)) ≤ ↑J.allowance :=
    (middle_bounds mem (Nat.mod_lt _ positive) (stride_at mem start (j+1))).2.2.1
  have room := (setup mem).2.2.2.2.2.2.2.2.1
  have lo : j*J.b^3 = J.b^3+d := by
    unfold d
    rw [Nat.add_comm,← Nat.succ_mul,show (j-1).succ=j by omega]
  have hi : (j+1)*J.b^3 = 2*J.b^3+d := by rw [Nat.succ_mul,lo]; omega
  have span : d+3*J.b^3 ≤ J.b^4 := by
    have le := Nat.mul_le_mul_right (J.b^3) high
    rw [Nat.succ_mul,hi,width] at le
    omega
  have h := accepted mem (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 5))
    (by omega : J.b^3+J.b^3 ≤ J.b^4) ok
  rw [show J.b^3+J.b^3 = 2*J.b^3 by omega,more] at h
  have chain := h.shift mem (show d=(j-1)*J.b^3 from rfl) span
    (point_room (by omega) allowed room) (point_room (by omega) finish room)
  rw [point_shift,point_shift,← lo,← hi] at chain
  exact chain

end Classification.General.LowerWord
