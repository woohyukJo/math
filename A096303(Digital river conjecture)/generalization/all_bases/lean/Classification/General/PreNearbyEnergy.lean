import Classification.General.PreNearbyDigit

/-!
For every positive gap g<L divisible by b-1, the sum of the
one-step energies, with a charge L for every overflow, is at most
b^e times the initial energy minus one. This strict unit of saving
eliminates the need for a separate stopping-time theorem.
-/
namespace Classification.General.PreNearby

variable {b L g m n e x : Nat}

theorem column (hb : 2 ≤ b) (size : g=(b-1)*m) (fit : g < L)
    (depth : Deep b L (n+m)) (low : x < b^m) :
    total (fun q => error b L (b^(n+m)) g (q*b^m+x)) (b^n) ≤
      if x+g < b^m then 0 else -1 := by
  split
  · rename_i small
    have le := total.mono (g:=fun _ => 0) (n:=b^n)
      (f:=fun q => error b L (b^(n+m)) g (q*b^m+x))
      (fun _ lt => regular_bound hb size small lt L)
    simpa only [total.const,Int.mul_zero] using le
  rename_i carry
  have room := width hb m
  let y := x+g-b^m
  have inside : y < b^m := by unfold y; omega
  have eq : x+g=b^m+y := by unfold y; omega
  obtain ⟨j,upper,split⟩ := index hb size low inside eq
  have mlow := Nat.le_mul_of_pos_left m (by omega : 0 < b-1)
  obtain ⟨wide,limit⟩ := depth
  have chargeSum : total (fun q => error b L (b^(n+m)) g (q*b^m+x)) (b^n-1) ≤
      -↑(b^(n-j):Nat) := by
    rw [total.congr (g:=charge b j) (fun q lt => borrow hb low inside eq lt split L)]
    exact saving hb j (by omega)
  have enough := Nat.lt_of_lt_of_le limit
    (Nat.pow_le_pow_right (by omega) (by omega : n+m-(3*L+1) ≤ n-j))
  have pos : 0 < b^n := Nat.pow_pos (by omega)
  have high : b^(n+m) ≤ (b^n-1)*b^m+x+g := by
    rw [Nat.pow_add,Nat.add_assoc,eq,← Nat.add_assoc,← Nat.succ_mul,
      show (b^n-1).succ=b^n by omega]
    exact Nat.le_add_right _ _
  have last := boundary hb (in_block low (by omega : b^n-1 < b^n)) high L
  have join : total (fun q => error b L (b^(n+m)) g (q*b^m+x)) (b^n-1+1) =
      total (fun q => error b L (b^(n+m)) g (q*b^m+x)) (b^n-1) +
      error b L (b^(n+m)) g ((b^n-1)*b^m+x) := rfl
  rw [Nat.sub_add_cancel pos] at join
  omega

theorem negative (hb : 2 ≤ b) (size : g=(b-1)*m) (pos : 0 < g) (fit : g < L)
    (depth : Deep b L (n+m)) :
    total (error b L (b^(n+m)) g) (b^(n+m)) ≤ -1 := by
  let f (x : Nat) := total (fun q => error b L (b^(n+m)) g (q*b^m+x)) (b^n)
  have positive : 0 < b^m := Nat.pow_pos (by omega)
  have first : total f (b^m-1) ≤ 0 := by
    have h := total.mono (n:=b^m-1) (f:=f) (g:=fun _ => 0)
      (fun i lt => by
        have step := column hb size fit depth (by omega : i < b^m)
        exact Int.le_trans step (by dsimp only; split <;> omega))
    simpa only [total.const,Int.mul_zero] using h
  have last : f (b^m-1) ≤ -1 := by
    have h := column hb size fit depth (by omega : b^m-1 < b^m)
    rwa [if_neg (by omega : ¬ b^m-1+g < b^m)] at h
  have rows : total (error b L (b^(n+m)) g) (b^(n+m)) = total f (b^m) := by
    have block := total.blocks (error b L (b^(n+m)) g) (b^n) (b^m)
    rw [← Nat.pow_add] at block
    exact block.trans (total.exchange (fun q x => error b L (b^(n+m)) g (q*b^m+x)) _ _)
  rw [rows,← Nat.sub_add_cancel positive,total]
  exact Int.le_trans (Int.add_le_add first last) (by decide)

theorem step_energy (hb : 2 ≤ b) (depth : Deep b L e)
    (dv : b-1 ∣ g) (pos : 0 < g) (fit : g < L) :
    total (trial b L (b^e) g) (b^e)+1 ≤ (↑(b^e : Nat):Int)*energy ↑g := by
  obtain ⟨m,size⟩ := dv
  have small := Nat.le_mul_of_pos_left m (by omega : 0 < b-1)
  have wide := depth.1
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : m ≤ e)
  have inside : g ≤ b^(n+m) := by have := pow_grows hb (n+m); omega
  have sum : total (cyclic b (b^(n+m)) g) (b^(n+m)) = (↑(b^(n+m) : Nat):Int)*g := by
    unfold cyclic
    rw [total.add,total.const,total.sub,
      total.cyclic (fun i => (digits b i:Int)) inside,Int.sub_self,Int.add_zero]
  have neg := negative hb size pos fit depth
  unfold error at neg
  rw [total.sub,total.const,total.sub,sum] at neg
  rw [energy,if_neg (by omega : (g:Int) ≠ 0),show (↑g:Int).natAbs=g from rfl,Int.mul_add]
  omega

end Classification.General.PreNearby
