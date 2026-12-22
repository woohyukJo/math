import Classification.Lag.Mass
import Classification.Lag.Wait
import Classification.Lag.Numeric

namespace Classification.Octal.Lag
open Cell Grid Envelope

variable {X Y T Z U k i x j y : Nat}

theorem strict (lo : 2≤k) (hi : k≤64) (lt : X<Y) (lim : Y≤440)
    (l : T≤Z) (u : Z<4096) (price : budget X T Y Z) :
    10020*span (wt (6+k)) (T*8^(k+2)) (Z*8^(k+2)) <
      goal*span (mass (6+k)) (X*8^k+1) (Y*8^k) := by
  by_cases eq : k=2
  · subst k;exact atTwo lt lim l u price
  have b := price.1
  rw [quickCorrect (by omega : Z≤8^4),quickCorrect (by omega : T≤8^4),
    quickCorrect (by omega : Y≤8^6),quickCorrect (by omega : X≤8^6)] at b
  have w := spanScale (k+2) l (by omega : Z≤8^4)
  have v := spanScale k (Nat.le_of_lt lt) (by omega : Y≤8^6)
  rw [show 4+(k+2)=6+k by omega] at w
  have cost := Nat.mul_le_mul_left 1000 (trimmed (by omega : 3≤k) hi lt (by omega))
  rw [← Nat.mul_assoc 1000 1000,show 1000*1000=goal by decide,v,← Nat.mul_assoc 1000 989] at cost
  apply Nat.lt_of_lt_of_le _ cost
  rw [w]
  have g := Nat.mul_lt_mul_of_pos_right b (Nat.pow_pos (by decide : 0<radixSum) (n:=k))
  rw [Nat.mul_assoc 10020,Nat.mul_assoc (total _ _ - _),← Nat.pow_add,
      Nat.add_comm 2,Nat.mul_assoc 989000] at g
  exact g

def AtEnd (k i x X T : Nat) := x≤X*8^(k+4)+allowance k ∧
  ∀ y, Track 3 0 i x (T*8^(k+2)) y → y≤X*8^(k+4)+allowance k

structure Row (X T Y U Z : Nat) : Prop where
  lt : X<Y
  lim : Y≤440
  time : T≤Z
  hi : Z<4096
  stop : Z≤U
  price : budget X T Y Z
  cost : ∀ q, Z≤q → q<U → O.s Y+2≤O.s q

theorem move (lo : 2≤k) (hi : k≤64) (tag : Tagged 2 3 0 i x)
    (start : AtEnd k i x X T) (g : Row X T Y U Z) : AtEnd k i x Y U := by
  have width (D : Nat) : D*8^(k+4)=4096*(D*8^k) := by
    rw [Nat.pow_add,← Nat.mul_assoc,Nat.mul_comm _ (8^4)]
  have size : 4096≤8^(k+4) := O.pow_mono (by omega : 4≤k+4)
  have tiny : allowance k<4096 := by unfold allowance;split <;> decide
  have gap : X*8^(k+4)+allowance k<Y*8^(k+4) := by
    have t := Nat.mul_le_mul_right (8^(k+4)) g.lt
    rw [Nat.succ_mul X] at t
    omega
  have sx := start.1
  refine ⟨by omega,?_⟩
  intro y p
  by_cases late : Z*8^(k+2)≤i
  · exact wait lo hi g.lim g.cost late (Nat.le_refl _) (by omega) tag p rfl
  obtain ⟨z,a,b⟩ := p.cutAt (by omega : i≤Z*8^(k+2)) (Nat.mul_le_mul_right _ g.stop)
  have step {r v : Nat} (early : T*8^(k+2)≤r)
      (small : v≤X*8^(k+4)+allowance k) (ph : Tagged 2 3 0 r v)
      (part : Track 3 0 r v (Z*8^(k+2)) z) : z≤Y*8^(k+4) := by
    by_cases done : z≤Y*8^(k+4)
    · exact done
    rw [width] at small done
    have lim : Y*8^k≤8^(6+k) := by
      rw [Nat.pow_add];exact Nat.mul_le_mul_right _ (by have := g.lim;omega)
    have time : Z*8^(k+2)≤8^(6+k) := by
      rw [show 6+k=4+(k+2) by omega,Nat.pow_add 8 4]
      exact Nat.mul_le_mul_right _ (by have := g.hi;omega)
    have price := Grid.passage (a:=2) (.inr rfl) lim
      (by rw [Nat.mul_add];omega : v<4096*(X*8^k+1)) time (by omega : 4096*(Y*8^k)≤z) ph part
    have f := strict lo hi g.lt g.lim g.time g.hi g.price
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans price
      (Nat.mul_le_mul_left _ (contained _ early (Nat.le_refl _)))) f)
  have bound : z≤Y*8^(k+4) := by
    by_cases l : T*8^(k+2)≤i
    · exact step l sx tag a
    obtain ⟨v,r,t⟩ := a.cutAt (by omega : i≤T*8^(k+2)) (Nat.mul_le_mul_right _ g.time)
    exact step (Nat.le_refl _) (start.2 v r) (r.tagged tag) t
  exact wait lo hi g.lim g.cost (Nat.le_refl _) (Nat.le_refl _) bound (a.tagged tag) b rfl

end Classification.Octal.Lag
