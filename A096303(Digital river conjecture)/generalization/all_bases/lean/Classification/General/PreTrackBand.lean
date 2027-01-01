import Classification.General.PreTrackRow
import Classification.General.PreMeshDepth

/-! For orders longer than 24 the row number itself varies with b.
In the last few units of the clock, the excess over half a row
is bounded by 2^j-j-1. The definition of the order keeps this
below one sixteenth of a row. -/
namespace Classification.General.PreTrack

variable {b n m t s : Nat}

def slack (j : Nat) := 2^j-(j+1)

def longLevel (b m n : Nat) :=
  if n=0 then m*b+b else
  if n=1 then m*b+b/2+m else m*b+b/2+slack (n+m-(b+6))

theorem row_edge (hb : 0<b) (lo : s<b) :
    rowTop b (m*b+s)=max (m*b+s+m+s) (m*b+m+b-3) := by
  rw [Nat.mul_comm m b, rowTop,Nat.mul_add_div hb,Nat.div_eq_of_lt lo,Nat.add_zero,
    Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt lo]

theorem slack_step (n m b : Nat) :
    2*slack (n+m-(b+6))+n+m≤slack (n+1+m-(b+6))+b+6 := by
  by_cases early : n+m<b+6
  · rw [show n+m-(b+6)=0 by omega,show n+1+m-(b+6)=0 by omega];simp [slack];omega
  let j := n+m-(b+6)
  have := pow_grows (Nat.le_refl 2) j
  rw [show n+1+m-(b+6)=j+1 by unfold j;omega]
  change 2*slack j+n+m≤_
  rw [slack,slack,Nat.pow_succ]
  have eq : j+b+6=n+m := by unfold j;omega
  omega

theorem slack_cap (size : 16*2^(m-6)≤b) (le : n≤b) :
    16*slack (n+m-(b+6))≤b := by
  have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : n+m-(b+6)≤m-6)
  unfold slack;omega

theorem long_bounds (size : 16*2^(m-6)≤b) (small : 8*m≤b) (le : n≤b) :
    m*b≤longLevel b m n ∧ longLevel b m n≤m*b+b := by
  have := slack_cap size le
  unfold longLevel;split <;> first | omega | split <;> omega

theorem long_next (hb : 128≤b) (size : 16*2^(m-6)≤b) (small : 8*m≤b)
    (lt : n<b) :
    rowTop b (longLevel b m n)≤longLevel b m (n+1)+(b/2+7+(b-1-n)) := by
  have pos : 0<b := by omega
  by_cases zero : n=0
  · subst n
    rw [longLevel,if_pos rfl,longLevel,if_neg (by decide),if_pos rfl]
    have eq := row_edge (m:=m+1) (s:=0) pos pos
    rw [Nat.add_zero,Nat.succ_mul] at eq
    rw [eq];omega
  by_cases one : n=1
  · subst n
    have bounds := long_bounds size small (by omega : 1+1≤b)
    rw [longLevel,if_neg (by decide),if_pos rfl, Nat.add_assoc (m*b) (b/2) m,
      row_edge pos (by omega : b/2+m<b)];omega
  have cap := slack_cap size (Nat.le_of_lt lt)
  have jump := slack_step n m b
  rw [longLevel,if_neg zero,if_neg one,longLevel,if_neg (by omega),if_neg (by omega)]
  rw [Nat.add_assoc (m*b) (b/2),row_edge pos (by omega : b/2+slack (n+m-(b+6))<b)]
  omega

def bar (b t : Nat) :=
  if meshExtra b=0 then bar24 b t else longLevel b (meshExtra b+24) (t%b)

theorem bar_bounds (hb : 128≤b) (t : Nat) :
    (meshExtra b+24)*b≤bar b t ∧ bar b t≤(meshExtra b+30)*b := by
  rw [bar]
  split
  · rename_i h
    rw [h];exact bar24_bounds hb t
  rename_i h
  obtain ⟨large,small⟩ := mesh_long (by omega : 0<meshExtra b)
  have size : 16*2^(meshExtra b+24-6)≤b := large
  have bound := long_bounds size small (Nat.le_of_lt (Nat.mod_lt t (by omega : 0<b)))
  simp only [Nat.add_mul] at bound ⊢
  omega

theorem bar_next (hb : 128≤b) (t : Nat) :
    rowTop b (bar b t)≤bar b (t+1)+(b/2+7+(b-1-t%b)) := by
  by_cases short : meshExtra b=0
  · simp only [bar,short,if_true]
    have := bar24_next hb t
    unfold ceiling at this;omega
  obtain ⟨large,small⟩ := mesh_long (by omega : 0<meshExtra b)
  have size : 16*2^(meshExtra b+24-6)≤b := large
  have lt := Nat.mod_lt t (by omega : 0<b)
  have bound := long_next hb size small lt
  simp only [bar,if_neg short]
  rw [← Nat.mod_add_mod t b 1]
  by_cases last : t%b+1=b
  · have cap := (long_bounds size small (show t%b+1≤b from lt)).2
    rw [last,Nat.mod_self]
    have eq : longLevel b (meshExtra b+24) 0=(meshExtra b+24)*b+b := rfl
    rw [eq];omega
  rw [Nat.mod_eq_of_lt (by omega : t%b+1<b)]
  exact bound

end Classification.General.PreTrack
