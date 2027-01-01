import Classification.General.PreNearbySum
import Classification.General.LevelCrossing

/-!
A purely integer substitute for the logarithmic potential of the
carry process. Add six to the absolute gap unless it vanishes.
On the first digit where the signed gap can become negative, the
non-carrying cases all collide. Their saving pays for the aggregate
overshoot of the carrying cases by a telescoping digit sum.
-/
namespace Classification.General.PreNearby

def energy (d : Int) := if d=0 then (0:Int) else (d.natAbs:Int)+6
def penalty (d : Int) := energy d-d-6

def raw (b j x : Nat) : Int :=
  ↑((b-1)*j : Nat)-1+(↑(digits b (x+1)):Int)-digits b x

def charge (b j x : Nat) := penalty (raw b j x)

variable {b j n d : Nat}

theorem positive {x : Int} (h : 0 < x) : penalty x=0 := by
  rw [penalty,energy,if_neg (by omega)]
  omega

theorem regular (hb : 2 ≤ b) (q j : Nat) (hd : d < b-1) :
    raw b j (q*b+d) = ↑((b-1)*j : Nat) := by
  have digit (u : Nat) (small : u < b) : digits b (q*b+u) = digits b q+u := by
    rw [Nat.mul_comm,digits_digit hb _ _ small]
  rw [raw,Nat.add_assoc,digit _ (by omega),digit _ (by omega)]
  omega

theorem rollover (hb : 2 ≤ b) (q j : Nat) :
    raw b (j+1) (q*b+(b-1)) = raw b j q := by
  have dig : digits b (q*b+(b-1)) = digits b q+(b-1) := by
    rw [Nat.mul_comm,digits_digit hb _ _ (by omega)]
  have next : digits b (q*b+(b-1)+1)=digits b (q+1) := by
    rw [Nat.add_assoc,Nat.sub_add_cancel (by omega : 1 ≤ b),← Nat.succ_mul]
    simpa using digits_shift hb (q+1) 1
  rw [raw,raw,dig,next,Nat.mul_succ]
  omega

theorem rows (hb : 2 ≤ b) (n : Nat) (f : Nat → Int) (v : Int)
    (normal : ∀ q, ∀ d < b-1, f (q*b+d)=v) :
    total f (b^(n+1)-1) =
      (↑(b^n : Nat):Int)*((↑(b-1 : Nat):Int)*v) +
        total (fun q => f (q*b+(b-1))) (b^n-1) := by
  have pos : 0 < b^n := Nat.pow_pos (by omega)
  have row (q) : total (fun d => f (q*b+d)) (b-1) = ↑(b-1 : Nat)*v :=
    (total.congr (normal q)).trans (total.const _ _)
  have full (q) : total (fun d => f (q*b+d)) b = ↑(b-1 : Nat)*v+f (q*b+(b-1)) := by
    have step : total (fun d => f (q*b+d)) (b-1+1) =
        total (fun d => f (q*b+d)) (b-1)+f (q*b+(b-1)) := rfl
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ b),row] at step
  have size : b^(n+1)-1=(b^n-1)*b+(b-1) := by
    rw [Nat.pow_succ,Nat.sub_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_left b pos
    omega
  rw [size,total.partition,total.blocks,row]
  have eq := total.congr (n:=b^n-1) (fun q _ => full q)
  rw [eq,total.add,total.const,Int.ofNat_sub pos,Int.ofNat_one,Int.sub_mul,Int.one_mul]
  omega

theorem first_charge (hb : 2 ≤ b) (n : Nat) :
    total (charge b 0) (b^(n+1)-1) ≤ -↑(b^(n+1) : Nat) := by
  have nonpos (x : Nat) : raw b 0 x ≤ 0 := by
    have := digits_add_le b x 1
    rw [digits_small hb _ hb] at this
    unfold raw
    rw [Nat.mul_zero]
    omega
  have split := rows hb n (fun i => charge b 0 i + 2*raw b 0 i) (-6)
    (by intro q d hd; dsimp only; rw [charge,regular hb q 0 hd]; simp [penalty,energy])
  have extra : total (fun q => charge b 0 (q*b+(b-1))+2*raw b 0 (q*b+(b-1))) (b^n-1) ≤ 0 := by
    have bound := total.mono (f:=fun q => charge b 0 (q*b+(b-1))+2*raw b 0 (q*b+(b-1)))
      (g:=fun _ => 0) (n:=b^n-1) (by
        intro q _
        have := nonpos (q*b+(b-1))
        dsimp only
        unfold charge penalty energy
        split <;> omega)
    simpa only [total.const,Int.mul_zero] using bound
  have value : total (raw b 0) (b^(n+1)-1) =
      (digits b (b^(n+1)-1):Int)-↑(b^(n+1)-1 : Nat) := by
    have eq (i : Nat) : raw b 0 i = ((digits b (i+1):Int)-digits b i)-1 := by
      unfold raw; rw [Nat.mul_zero]; omega
    rw [total.congr (fun i _ => eq i),total.sub,total.const,Int.mul_one]
    have tel := total.telescope (fun i => (digits b i:Int)) (b^(n+1)-1)
    rw [digits_zero] at tel
    omega
  dsimp only at split
  rw [total.add,total.mul,value,← Int.mul_assoc,← Int.ofNat_mul] at split
  have large : b^n ≤ b^n*(b-1) := Nat.le_mul_of_pos_right _ (by omega)
  have size : b^(n+1)=b^n*(b-1)+b^n := by
    rw [← Nat.mul_succ,show (b-1).succ=b by omega,Nat.pow_succ]
  omega

theorem saving (hb : 2 ≤ b) (j : Nat) (space : j < n) :
    total (charge b j) (b^n-1) ≤ -↑(b^(n-j) : Nat) := by
  induction j generalizing n with
  | zero =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from space)
    rw [Nat.sub_zero]
    exact first_charge hb k
  | succ j ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
    have main := rows hb k (charge b (j+1)) 0 (by
      intro q d hd
      rw [charge,regular hb q _ hd]
      apply positive
      exact Int.ofNat_lt.mpr (Nat.mul_pos (by omega) (Nat.succ_pos _)))
    rw [Int.mul_zero,Int.mul_zero,Int.zero_add] at main
    have eq (q) : charge b (j+1) (q*b+(b-1))=charge b j q := by
      rw [charge,charge,rollover hb]
    rw [main,total.congr (fun i _ => eq i),show k+1-(j+1)=k-j by omega]
    exact ih (by omega)

end Classification.General.PreNearby
