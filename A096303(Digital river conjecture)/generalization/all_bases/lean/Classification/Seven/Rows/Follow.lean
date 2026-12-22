import Classification.Seven.Rows.Defs

namespace Classification.Seven.Rows
open Clock

variable {h c i j x y : Nat} {v : Nat → Int}

theorem follow (g : Flow h c v) (eq : v i=(x:Int)) (time : j≤7^h)
    (clean : ∀ t, i≤t → t<j → ¬Repeat h c t (v t)) (p : Path c i x j y) :
    v j=(y:Int) := by
  induction p with
  | refl => exact eq
  | @step i x z j y a r ih =>
    have := r.order
    have b := g.plain (by omega : i<7^h) (clean _ (Nat.le_refl _) this)
    rw [eq,trial,if_pos (by omega),Int.toNat_ofNat] at b
    exact ih (by omega) time (fun t l u => clean t (by omega) u)

theorem forced (g : Flow h c v) (eq : v i=(x:Int)) (time : j≤7^h)
    (hit : 7^h≤y) (p : Path c i x j y) :
    ∃ t, i≤t ∧ t<j ∧ Repeat h c t (v t) := by
  apply Classical.byContradiction
  intro none
  have same := follow g eq time (fun t l u r => none ⟨t,l,u,r⟩) p
  have := g.high j time
  omega

end Classification.Seven.Rows
