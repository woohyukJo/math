import Classification.General.PreNearbyEnergy

/-!
A finite sequence of independent residues. Before testing the carry
we translate a residue to the lower member of the current pair. The
translation depends only on earlier residues, so the available sum is
unchanged. A carry beyond the retained digits counts as failure.
-/
namespace Classification.General.PreNearby

def cube (B : Nat) : Nat → (List Nat → Int) → Int
  | 0, f => f []
  | n+1, f => total (fun i => cube B n (fun xs => f (i::xs))) B

variable {b B n : Nat} {f g : List Nat → Int}

theorem cube.const (B n : Nat) (v : Int) : cube B n (fun _ => v)=↑(B^n : Nat)*v := by
  induction n with
  | zero => simp [cube]
  | succ n ih =>
    rw [cube]
    simp only [ih,total.const,Nat.pow_succ',Int.ofNat_mul,Int.mul_assoc]

theorem cube.mono (h : ∀ xs, f xs ≤ g xs) : cube B n f ≤ cube B n g := by
  induction n generalizing f g with
  | zero => exact h _
  | succ n ih => rw [cube,cube]; exact total.mono (fun _ _ => ih (fun _ => h _))

theorem cube.add (B n : Nat) (f g : List Nat → Int) :
    cube B n (fun xs => f xs+g xs)=cube B n f+cube B n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [cube,cube,cube,← total.add]
    exact total.congr (fun _ _ => ih _ _)

def offset (B : Nat) (z : Int) := if z < 0 then B-z.natAbs else 0

def turn (b : Nat) (z : Int) (x : Nat) :=
  if z < 0 then -inc b z.natAbs x else inc b z.natAbs x

def failed (b B : Nat) : Int → List Nat → Int
  | z, [] => if z=0 then 0 else 1
  | z, i::xs =>
    let x := (i+offset B z)%B
    if x+z.natAbs < B then failed b B (turn b z x) xs else 1

theorem failed.range (b B : Nat) (z : Int) (xs : List Nat) :
    failed b B z xs=0 ∨ failed b B z xs=1 := by
  induction xs generalizing z with
  | nil => simp [failed]; exact Classical.em _
  | cons i xs ih =>
    rw [failed]
    split
    · exact ih _
    · exact Or.inr rfl

theorem failed.zero (b : Nat) (pos : 0 < B) (xs : List Nat) : failed b B 0 xs=0 := by
  induction xs with
  | nil => simp [failed]
  | cons i xs ih =>
    have eq (x : Nat) : turn b 0 x=0 := by simp [turn,inc]
    simp only [failed,eq,Int.natAbs_zero,Nat.add_zero,if_pos (Nat.mod_lt _ pos),ih]

def cost (b B n : Nat) (z : Int) (x : Nat) :=
  if x+z.natAbs < B then cube B n (failed b B (turn b z x)) else (↑(B^n : Nat):Int)

theorem failed.sum (b B n : Nat) (z : Int) :
    cube B (n+1) (failed b B z)=total (cost b B n z) B := by
  have le : offset B z ≤ B := by unfold offset; split <;> omega
  rw [cube,← total.cyclic (cost b B n z) le]
  apply total.congr
  intro i _
  dsimp only
  unfold cost
  split
  · rename_i active
    simp only [failed,if_pos active]
  rename_i over
  simp only [failed,if_neg over,cube.const,Int.mul_one]

theorem turn.dvd {z : Int} (hb : 2 ≤ b) (dv : b-1 ∣ z.natAbs) (x : Nat) :
    b-1 ∣ (turn b z x).natAbs := by
  have eq := closes hb dv x
  rw [turn]
  split
  · rw [Int.natAbs_neg]; exact Int.natAbs_dvd_natAbs.mpr eq
  exact Int.natAbs_dvd_natAbs.mpr eq

theorem turn.energy_eq (b : Nat) (z : Int) (x : Nat) :
    energy (turn b z x)=energy (inc b z.natAbs x) := by
  unfold turn
  split
  · simp [energy]
  rfl

end Classification.General.PreNearby
