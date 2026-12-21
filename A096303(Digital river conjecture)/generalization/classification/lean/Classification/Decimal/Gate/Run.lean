import Classification.Decimal.Gate.Local
import Classification.Decimal.Gate.Hold

namespace Classification.Decimal.Restart
open Ascend Speed

variable {m i x : Nat}

theorem runUp (hm : 3≤m) (time : i≤10^(m+1)) (top : 9*10^m≤x) :
    ∃ t y, t≤10^(m-1) ∧ 10^(m+1)≤y ∧ Path 3 i x (10^(m+1)+t) y := by
  obtain ⟨t,z,lim,tiny,high,p⟩ := available hm time top
  let U := 10^(m+1)
  let B := 9*10^m
  have s : D.s U=1 := D.powSum _
  have q : D.s B=9 := nineSum m
  have bound : ∃ j y, j≤10^(m-1) ∧ 10^m≤y ∧ Path 11 t (z-B) j y := by
    by_cases eq : m=3
    · have := speed100 (by omega : 10≤11) (tiny eq) (z-B)
      rw [eq]
      exact this
    obtain ⟨j,y,l,b,r⟩ := speedTen (by omega : 10≤11)
      (show 3≤m-1 by omega) lim (z-B)
    rw [← Nat.pow_succ',show (m-1).succ=m by omega] at b
    exact ⟨j,y,l,b,r⟩
  obtain ⟨j,y,hj,hy,r⟩ := bound
  have price : 11+D.s U=3+D.s B := by omega
  have cd : 10^(m-1) ∣ U := Nat.pow_dvd_pow 10 (by omega)
  have pd : 10^m ∣ B := Nat.dvd_mul_left _ _
  obtain ⟨k,w,hk,up,g⟩ := translate price (fun _ => prefixDigits cd)
    (fun _ => prefixDigits pd) r hj hy
  rw [Nat.add_sub_of_le (show B≤z from high)] at g
  have lo := g.order
  have goal : U≤w := by unfold B at up;unfold U;rw [Nat.pow_succ];omega
  refine ⟨k-U,w,by omega,goal,?_⟩
  change Path _ _ _ (U+(k-U)) _
  rw [Nat.add_sub_of_le (by omega : U≤k)]
  exact p.trans g

end Classification.Decimal.Restart
