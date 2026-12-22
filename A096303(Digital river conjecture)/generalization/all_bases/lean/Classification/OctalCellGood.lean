import Classification.OctalCellClock
namespace Classification.Octal.Cell
variable {k j x n : Nat}

/-- The only loss when adding a digit is confined to the beginning
    of each copy. For k up to three even that loss is zero. -/
theorem preserve (hj : j<8) (hx : x<8^k) (safe : k-3≤x) (old : Good x) :
    Good (j*8^k+x) := by
  intro z lt
  have e : O.s (j*8^k+x)=O.s j+O.s x := O.prefixSum j k _ hx
  rw [e]
  have origin : 4096*(j*8^k+x)=j*8^(4+k)+4096*x := by
    rw [Nat.mul_add,Nat.pow_add,Nat.mul_left_comm 4096 j]
  rw [origin] at lt ⊢
  by_cases before : z<j*8^(4+k)
  · have h : z<8^(k+5) := by
      have b := Nat.mul_le_mul_right (8^(4+k)) (Nat.le_of_lt hj)
      rw [← Nat.pow_succ',show (4+k).succ=k+5 by omega] at b
      omega
    have : O.s z≤7*(k+5) := O.lowDigits (k+5) z h
    omega
  let u := z-j*8^(4+k)
  have a : u<4096*x := by unfold u;omega
  have h : u<8^(4+k) := by rw [Nat.pow_add];change u<4096*8^k;omega
  have t : O.s (j*8^(4+k)+u)=O.s j+O.s u := O.prefixSum j (4+k) u h
  have := old _ a
  rw [show z=j*8^(4+k)+u by unfold u;omega,t]
  omega

theorem massCopy (hj : j<8) (hx : x<8^k) (safe : k-3≤x) :
    factor j*mass k x≤mass (k+1) (j*8^k+x) := by
  by_cases g : Good x
  · rw [goodMass g,goodMass (preserve hj hx safe g),weightSplit hj hx];omega
  rw [mass,if_neg g,Nat.mul_zero];omega

theorem piece (hj : j<8) (hn : n≤8^k) :
    total (mass (k+1)) (j*8^k)+factor j*total (mass k) n ≤
      total (mass (k+1)) (j*8^k+n)+factor j*(den^k*min n (k-3)) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have past := ih (by omega)
    rw [← Nat.add_assoc (j*8^k) n 1,total,total,Nat.mul_add]
    by_cases safe : k-3≤n
    · have := massCopy hj (show n<8^k from hn) safe
      rw [Nat.min_eq_right (by omega : k-3≤n+1)]
      rw [Nat.min_eq_right safe] at past
      omega
    have h : mass k n≤den^k := by
      unfold mass;split
      · exact most hn
      omega
    have := Nat.mul_le_mul_left (factor j) h
    rw [Nat.min_eq_left (by omega : n+1≤k-3),Nat.mul_succ,Nat.mul_add]
    rw [Nat.min_eq_left (by omega : n≤k-3)] at past
    omega

def loss (k : Nat) := den^k*(k-3)

theorem copies (k : Nat) :
    radixSum*total (mass k) (8^k)≤total (mass (k+1)) (8^(k+1))+radixSum*loss k := by
  have one (j : Nat) (hj : j<8) :
      total (mass (k+1)) (j*8^k)+factor j*total (mass k) (8^k)≤
        total (mass (k+1)) ((j+1)*8^k)+factor j*loss k := by
    have g := piece hj (Nat.le_refl (8^k))
    have grow : k<8^k := O.grows k
    rw [Nat.min_eq_right (by omega : k-3≤8^k)] at g
    rw [Nat.succ_mul];exact g
  have sum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (one 0 (by decide)) (one 1 (by decide)))
    (Nat.add_le_add (one 2 (by decide)) (one 3 (by decide))))
    (Nat.add_le_add (Nat.add_le_add (one 4 (by decide)) (one 5 (by decide)))
      (Nat.add_le_add (one 6 (by decide)) (one 7 (by decide))))
  simp only [Nat.zero_mul,total,Nat.reduceAdd] at sum
  rw [show 8^(k+1)=8*8^k from Nat.pow_succ']
  unfold radixSum
  simp only [Nat.add_mul]
  omega

end Classification.Octal.Cell
