import Classification.General.PreShortChain
import Classification.General.PreInnerFinite
import Classification.General.PreNextFixed

/-! Monotonicity of the fast-band prices and the unrestricted launch
condition used by the tracking arguments. -/
namespace Classification.General

namespace PreInner

open Mass

variable {b j d : Nat} {A a : Int} {z y : Weight}

private theorem lower_power {r s X Y : Nat} (hz : z.Valid) (le : r ≤ s)
    (high : z.q^s * X < z.n^s * Y) : z.q^r * X < z.n^r * Y := by
  obtain ⟨k,e⟩ := Nat.le.dest le
  rw [← e,Nat.add_comm r,Nat.pow_add,Nat.pow_add, Nat.mul_assoc,Nat.mul_assoc] at high
  have step := Nat.pow_le_pow_left (Nat.le_of_lt hz.2) k
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ step) high)

theorem Tests.weaken (tests : Tests b j d A z y) (hz : z.Valid) (hy : y.Valid)
    (le : a ≤ A) : Tests b j d a z y := by
  obtain ⟨j₀,j₁,d₀,d₁,left,right⟩ := tests
  exact ⟨j₀,j₁,d₀,d₁,lower_power hz (by omega) left,lower_power hy (by omega) right⟩

/-- Both rational tests become easier at smaller comparison prices. -/
theorem Rates.coarse (rates : Rates b) (hb : 128 ≤ b) (top : b ≤ 256)
    (le : a ≤ price b) : Coarse b a := by
  obtain ⟨left,right,test⟩ := prices hb top
  exact (test.weaken left.1 right.1 le).coarse (by omega)
    (rates.support hb left) (rates.support hb right)

end PreInner

namespace PreFourth

def Lower (b a : Nat) (allow : Int → Prop) (n : Nat) : Prop :=
  ∀ {m : Nat} {p : Int} {x : Nat → Int},
    (m=n ∨ m=n+1) → allow p → Chart.Normal b a ⟨0,x 0⟩ p →
    -(3:Int)*↑((b-1)*m : Nat) ≤ 2*x 0 →
    PreNext.Run b m a (b^(n-1)) x → (∀ t, t < b^(n-1) → x t < ↑(b^n : Nat)) →
      2*((↑(b^n : Nat):Int)-x (b^(n-1))) ≤ 3*↑((b-1)*n : Nat)

theorem Lower.small {b a n : Nat} {allow : Int → Prop} (law : Lower b a allow n) :
    PreNext.Lower b a allow n :=
  fun claim ok tag low _ step miss => law claim ok tag low step miss

theorem price {b g : Nat} (hb : 128 ≤ b) (hg : g ≤ (b+1)/2+3) :
    (↑(g+4 : Nat) : Int) ≤ PreInner.price b := by
  unfold PreInner.price
  omega

theorem stages {r : Obstruction.Row} {g K i : Nat} {d : Int}
    (hr : r ∈ Obstruction.rows) (src : PreShort.Input r.b g K d (Matched.Group r i))
    (rates : PreInner.Rates r.b)
    (law : ∃ N, ∀ n ≥ N, Lower r.b (g+4) (Matched.Group r i) n) :
    ∃ T W N, ∀ k ≥ N, PreNext.Stage r.b (g+4) (Matched.Group r i) T W k := by
  obtain ⟨N,lower⟩ := law
  exact PreNext.stages hr src.base i
    (rates.coarse src.base src.top (price src.base src.high))
    ⟨N,fun n hn => Lower.small (lower n hn)⟩

end PreFourth
end Classification.General
