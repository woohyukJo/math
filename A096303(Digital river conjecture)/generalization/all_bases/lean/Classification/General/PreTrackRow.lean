import Classification.General.Digits

/-! A common fresh-deficit envelope for every base from 128.
In units of b/256 the first ten clocks bring the ceiling down
to 24.5b. This level is invariant up to the last eighteen clocks,
whose whole rise fits below the initial 29b. -/
namespace Classification.General.PreTrack

def rowTop (b X : Nat) :=
  max (X+X/b+X%b) (b*(X/b)+X/b+b-3)

def ceiling (b n X : Nat) :=
  max (24*b) (rowTop b X-(b/2+7+(b-1-n)))

variable {b t n X y : Nat}

theorem row_bound (hb : 128 ≤ b) (cap : X < b*b) (hy : y ≤ X) :
    y+digits b y ≤ rowTop b X := by
  have pos : 0 < b := by omega
  have small : y/b < b := by
    rw [Nat.div_lt_iff_lt_mul pos]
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

/-- A normalized upper bound on the leading term of the row maximum.
The remaining digit contribution is at most the row number. -/
def leading (s : Nat) := 256*(s/256)+max 256 (2*(s%256))

theorem scaled (hb : 128≤b) {s : Nat} (cap : 256*X≤s*b) :
    256*rowTop b X≤leading s*b+256*(s/256) := by
  have pos : 0<b := by omega
  have rem := Nat.mod_lt X pos
  have eq := Nat.div_add_mod X b
  have low := Nat.mul_le_mul_left 256 (Nat.div_mul_le_self X b)
  rw [← Nat.mul_assoc] at low
  have lt : X/b≤s/256 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<256)).mpr
    rw [Nat.mul_comm]
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans low cap) pos
  have ind := Nat.div_add_mod s 256
  have top := Nat.mul_le_mul_right b (Nat.le_max_left 256 (2*(s%256)))
  have twice := Nat.mul_le_mul_right b (Nat.le_max_right 256 (2*(s%256)))
  rw [Nat.mul_assoc] at twice
  rw [rowTop,leading,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (s/256) b]
  by_cases same : X/b=s/256
  · have h := Nat.mul_le_mul_right b (Nat.le_of_eq ind.symm)
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (s/256) b] at h
    rw [same] at eq ⊢
    omega
  have more := Nat.mul_le_mul_left b (by omega : X/b+1≤s/256)
  rw [Nat.mul_succ] at more;omega

def shift (s n a : Nat) := max 6144 (leading s+2*(s/256)+2*n-a)

def front : Nat → Nat
  | 0 => 7424
  | n+1 => shift (front n) n 395

def back : Nat → Nat
  | 0 => 6272
  | n+1 => shift (back n) n 175

theorem scans :
    (List.range 11).all (fun j => decide (6144≤front j ∧ front j≤7424)) = true ∧
    (List.range 19).all (fun j => decide (6144≤back j ∧ back j≤7424)) = true ∧
    front 10=6181 ∧ back 18=7421 := by decide +kernel

def level (b n : Nat) := if n<10 then front n else back (n+18-b)

theorem checked (le : n≤b) : 6144≤level b n ∧ level b n≤7424 := by
  unfold level
  split
  · exact of_decide_eq_true (List.all_eq_true.mp scans.1 n (List.mem_range.mpr (by omega)))
  exact of_decide_eq_true (List.all_eq_true.mp scans.2.1 (n+18-b) (List.mem_range.mpr (by omega)))

theorem front_step (hb : 128≤b) {s : Nat} (lo : 6144≤s) (cap : 256*X≤s*b)
    (fit : n<10) : 256*ceiling b n X≤shift s n 395*b := by
  have top := scaled hb cap
  have floor := Nat.mul_le_mul_right b (Nat.le_max_left 6144 (leading s+2*(s/256)+2*n-395))
  have enough : leading s+2*(s/256)+2*n≤shift s n 395+395 := by unfold shift;omega
  have more := Nat.mul_le_mul_right b enough
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul (shift s n 395)] at more
  have kick := Nat.mul_le_mul_left (2*(s/256)+2*n-11) hb
  simp only [Nat.sub_mul,Nat.add_mul] at kick
  change 6144*b≤shift s n 395*b at floor
  unfold ceiling;omega

theorem back_step (hb : 128≤b) {s : Nat} (lo : 6144≤s) (cap : 256*X≤s*b)
    (fit : n<b) (late : b≤n+18) :
    256*ceiling b n X≤shift s (n+18-b) 175*b := by
  let k := n+18-b
  have top := scaled hb cap
  have floor := Nat.mul_le_mul_right b (Nat.le_max_left 6144 (leading s+2*(s/256)+2*k-175))
  have enough : leading s+2*(s/256)+2*k≤shift s k 175+175 := by unfold shift;omega
  have more := Nat.mul_le_mul_right b enough
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul (shift s k 175)] at more
  have kick := Nat.mul_le_mul_left (2*(s/256)+2*k-47) hb
  simp only [Nat.sub_mul,Nat.add_mul] at kick
  change 6144*b≤shift s k 175*b at floor
  change 256*ceiling b n X≤shift s k 175*b
  unfold ceiling;unfold k at *;omega

theorem middle_step (hb : 128≤b) (cap : 256*X≤6272*b) (early : n+18<b) :
    256*ceiling b n X≤6272*b := by
  have top := scaled hb cap
  change 256*rowTop b X≤6400*b+6144 at top
  unfold ceiling;omega

theorem level_step (hb : 128≤b) (fit : n<b) (cap : 256*X≤level b n*b) :
    256*ceiling b n X≤level b (n+1)*b := by
  have lo := (checked (Nat.le_of_lt fit)).1
  by_cases head : n<10
  · have bound := front_step hb lo cap head
    rw [level,if_pos head,← front] at bound
    by_cases short : n+1<10
    · rwa [level,if_pos short]
    rw [show n.succ=10 by omega,scans.2.2.1] at bound
    rw [level,if_neg short,show n+1+18-b=0 by omega,back];omega
  by_cases early : n+18<b
  · rw [level,if_neg head,show n+18-b=0 by omega,back] at cap
    rw [level,if_neg (by omega),show n+1+18-b=0 by omega,back]
    exact middle_step hb cap early
  have bound := back_step hb lo cap fit (by omega)
  rw [level,if_neg head,← back] at bound
  rw [level,if_neg (by omega),show n+1+18-b=n+18-b+1 by omega]
  exact bound

def bar24 (b t : Nat) := level b (t%b)*b/256

theorem bar24_bounds (hb : 128≤b) (t : Nat) :
    24*b≤bar24 b t ∧ bar24 b t≤30*b := by
  obtain ⟨lo,hi⟩ := checked (Nat.le_of_lt (Nat.mod_lt t (by omega : 0<b)))
  have := Nat.mul_le_mul_right b lo
  have := Nat.mul_le_mul_right b hi
  unfold bar24;omega

theorem bar24_next (hb : 128≤b) (t : Nat) :
    ceiling b (t%b) (bar24 b t)≤bar24 b (t+1) := by
  have fit := Nat.mod_lt t (by omega : 0<b)
  have cap : 256*bar24 b t≤level b (t%b)*b := Nat.mul_div_le _ _
  have jump := level_step hb fit cap
  change _ ≤ level b ((t+1)%b)*b/256
  rw [← Nat.mod_add_mod t b 1]
  by_cases edge : t%b+1=b
  · have := Nat.mul_le_mul_right b (checked (Nat.le_refl b)).2
    rw [edge] at jump ⊢
    rw [Nat.mod_self,level,if_pos (by decide : 0<10),front];omega
  rw [Nat.mod_eq_of_lt (by omega : t%b+1<b)];omega

end Classification.General.PreTrack
