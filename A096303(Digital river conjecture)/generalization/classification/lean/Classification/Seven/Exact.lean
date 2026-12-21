import Classification.Seven.Cell.Delay
import Classification.Seven.Delay
import Classification.Seven.Passage

namespace Classification.Seven

theorem delay : Delay := by
  intro r i j x y hr low time tag p
  have room : x<7^(r-3) := by
    have : 0<7^(r-3) := R.pow_pos _
    omega
  have eq : r-4+1=r-3 := by omega
  have g := Cell.early (by omega : 3≤r-4) (by rwa [eq] : x<7^(r-4+1))
    (by rwa [eq] : j≤50*7^(r-4+1)) tag p
  rwa [Nat.add_sub_of_le (by omega : 4≤r)] at g

theorem large : Large := fun _ hr => word delay hr

/-- Both phases have fixed first outputs. Every input height of
    the resulting path is strictly below the target. -/
theorem firstPassage {h i x : Nat} (hh : 8≤h) (early : i≤7^(h-1))
    (small : x<7^(h-4)) (start : i≤x) (tag : Tagged 1 0 i x) :
    (phase 1 0 i x=(if i%2=0 then 4 else 2) ∧ Below 1 (7^h) i x (7^h-228) (7^h+4)) ∨
    (phase 1 0 i x=(if i%2=0 then 2 else 4) ∧ Below 1 (7^h) i x (7^h-186) (7^h+8)) :=
  passage large hh early small start tag

end Classification.Seven
