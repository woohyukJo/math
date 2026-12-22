import Classification.OctalCellPassage
namespace Classification.Octal.Cell

def den : Nat := 6^7
def factor (q : Nat) := 5^q*6^(7-q)
def radixSum := factor 0+factor 1+factor 2+factor 3+factor 4+factor 5+factor 6+factor 7

variable {k j n x h : Nat}

theorem most (hx : x<8^k) : wt k x≤den^k := by
  have g := smaller (Nat.zero_le _) (show O.s x≤7*k from O.lowDigits k x hx)
  simpa only [wt,price,Nat.pow_zero,Nat.one_mul,Nat.sub_zero,den,Nat.pow_mul] using g

theorem weightSplit (hj : j<8) (hx : x<8^k) :
    wt (k+1) (j*8^k+x)=factor j*wt k x := by
  have s : O.s (j*8^k+x)=O.s j+O.s x := O.prefixSum j k _ hx
  have h : O.s x≤7*k := O.lowDigits k _ hx
  unfold wt price factor
  rw [s,O.small j hj,show 7*(k+1)-(j+O.s x)=7-j+(7*k-O.s x) by omega,
    Nat.pow_add,Nat.pow_add]
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem weightLong (n : Nat) (hx : x<8^k) :
    wt (n+k) x=den^n*wt k x := by
  have h : O.s x≤7*k := O.lowDigits k _ hx
  unfold wt price den
  rw [show 7*(n+k)-O.s x=7*n+(7*k-O.s x) by rw [Nat.mul_add];omega,
    Nat.pow_add,← Nat.pow_mul]
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem massLong (n : Nat) (hx : x<8^k) :
    mass (n+k) x=den^n*mass k x := by
  unfold mass
  split
  · exact weightLong n hx
  rw [Nat.mul_zero]

theorem totalSplit (hj : j<8) (hn : n≤8^k) :
    total (wt (k+1)) (j*8^k+n)=total (wt (k+1)) (j*8^k)+factor j*total (wt k) n := by
  induction n with
  | zero => simp only [total,Nat.mul_zero,Nat.add_zero]
  | succ n ih =>
    rw [← Nat.add_assoc,total,ih (by omega),weightSplit hj hn,total, Nat.mul_add,Nat.add_assoc]

theorem whole (k : Nat) : total (wt k) (8^k)=radixSum^k := by
  induction k with
  | zero =>
    change total (wt 0) 1=_
    rw [total,total,wt,O.s_zero];decide
  | succ k ih =>
    have g (j : Nat) (hj : j<8) :
        total (wt (k+1)) ((j+1)*8^k)=total (wt (k+1)) (j*8^k)+factor j*radixSum^k := by
      rw [Nat.succ_mul,totalSplit hj (Nat.le_refl _),ih]
    rw [Nat.pow_succ',g 7 (by decide),g 6 (by decide),g 5 (by decide),
      g 4 (by decide),g 3 (by decide),g 2 (by decide),g 1 (by decide),g 0 (by decide),
      Nat.zero_mul,total,Nat.zero_add]
    simp only [← Nat.add_mul]
    exact Nat.pow_succ'.symm

theorem constantScale {f g : Nat → Nat} {v N : Nat}
    (eq : ∀ i<N, f i=v*g i) : total f N=v*total g N := by
  induction N with
  | zero => simp only [total,Nat.mul_zero]
  | succ n ih =>
    rw [total,total,eq n (by omega),ih (fun i h => eq i (by omega)),Nat.mul_add]

theorem shortTotal (n k : Nat) : total (wt (n+k)) (8^k)=den^n*radixSum^k := by
  rw [← whole k]
  exact constantScale (fun _ h => weightLong n h)

theorem goodTotal (n k : Nat) :
    total (mass (n+k)) (8^k)=den^n*total (mass k) (8^k) :=
  constantScale (fun _ h => massLong n h)

end Classification.Octal.Cell
