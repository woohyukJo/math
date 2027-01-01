import Classification.General.GroupData
import Classification.General.RadixGCD

/-! Powers b^k eventually generate exactly the same additive
subgroup of the phase indices. Eight steps suffice because the
period on every checked row is less than 256. -/
namespace Classification.General.PreTag

variable {b e k s i j : Nat} {r : Obstruction.Row}

theorem gcd_eq (hr : r ∈ Obstruction.rows) (hk : 8 ≤ k) :
    Nat.gcd r.ell (r.b^k) = r.groups := by
  have h := Obstruction.row_metadata hr
  simp only [Obstruction.Row.metadata,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨bounds,_⟩,_⟩,eq⟩,_⟩,_⟩ := h
  rw [Radix.settles (R:=8) (by omega) (by change r.ell<256;omega) hk]
  exact eq

/-- Any two indices in one group are connected by forward jumps
of exactly b^k clocks. There is no divisibility restriction on b-1. -/
theorem reach (hr : r ∈ Obstruction.rows) (hk : 8 ≤ k)
    (same : i%r.groups=j%r.groups) :
    ∃ n, (n*r.b^k+i)%r.ell = j%r.ell := by
  obtain ⟨n,_,hit⟩ := Radix.rotate (b:=r.b^k) (i:=i) (j:=j)
    (Obstruction.row_period hr).pos (by rwa [gcd_eq hr hk])
  exact ⟨n,hit⟩

end Classification.General.PreTag
