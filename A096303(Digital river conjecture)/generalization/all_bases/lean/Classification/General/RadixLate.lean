import Classification.General.RadixPassage
import Classification.General.LateTail
import Classification.General.DelayedWord

/-! For an arbitrary group, a peak bound at d-1 controls the final depth of a late ordinary portion after removal of q clock cells. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t S E H R f z d w r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

variable {G : Nat → Nat}

variable {A C : Int} {Y B W T U d0 : Nat}
open FiniteEntrance

open Matched
variable {q F M' : Nat} {d p : Int} {σ : Chart.State}

def Late (c : Orbit b) (i : Nat) (d : Int) (h M : Nat) :=
  ∀ {A : Int} {q lo : Nat} {f : Nat → Nat} {p : Int}, A-q≤d →
    q*b^(h-1)+h^3<lo → lo≤b^h → f lo≤b*h →
    ExactPortion b A lo (b^h) f → c.Group i p → PortionPhase b A lo (b^h) f p →
    f (b^h)≤M*h

theorem Orbit.rotates (c : Orbit b) (i : Nat) (le : c.len≤h) :
    Rotates (b^h) (c.Group i) :=
  c.rotate_group (Nat.lt_of_le_of_lt le (pow_grows (Nat.le_refl 2) h)) i

theorem Orbit.late (peak : LinearPeak b d K (c.Group i)) (top : d≤↑(b-1:Nat)) :
    ∃ M, ∀ h≥M, Late c i d h M := by
  have base := c.base
  have hb : 2≤b := by omega
  obtain ⟨U,W,delay⟩ := quadratic_delay hb peak (fun _ le => c.rotates i le) top
  refine ⟨U*(b+1)^2+W*(b+1)+1+c.len,?_⟩
  intro h hh A q lo f p price late le small seg ok phase
  have span : b*h+1≤(b+1)*h := by rw [Nat.succ_mul];omega
  have onset : U*(b*h+1)^2≤h^3 := by
    calc
      _ ≤ U*((b+1)*h)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left span _)
      _ = U*(b+1)^2*h^2 := by rw [Nat.mul_pow,Nat.mul_assoc]
      _ ≤ h*h^2 := Nat.mul_le_mul_right _ (by omega)
      _ = h^3 := (Nat.pow_succ' (n:=2)).symm
  have hq : q<b := by
    apply Nat.lt_of_mul_lt_mul_right (a:=b^(h-1))
    rw [← Nat.pow_succ',show (h-1).succ=h by omega];omega
  have start : q*b^(h-1)≤lo := by omega
  have lower := drop_top hb (by omega) seg start (Nat.le_refl _)
  have tag := drop_top_phase hb (by omega) hq seg phase le start (Nat.le_refl _)
  have group := c.rotates i (by omega : c.len≤h-1) (q*b^(h-1)) (Nat.dvd_mul_left _ _) p ok
  have first : Matched.drop (q*b^(h-1)) 0 f (lo-q*b^(h-1))≤b*h := by
    rwa [drop_eval _ _ start,Nat.sub_zero]
  have result := (delay price (by omega) (by omega) first lower group tag).1
  rw [drop_eval _ _ (Nat.le_trans start le),Nat.sub_zero] at result
  exact Nat.le_trans result (Nat.le_trans (Nat.mul_le_mul_left W span)
    (by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right _ (by omega)))

theorem Late.exit (bound : Late c i d h M)
    (price : A-q≤d)
    (tail : Chart.PositiveTail b (b^h) ((b-1)*h) A σ l n)
    (late : q*b^(h-1)+h^3<(Chart.run b (b^h) ((b-1)*h) A σ l).clock)
    (last : (Chart.run b (b^h) ((b-1)*h) A σ n).clock=b^h)
    (init : (Chart.run b (b^h) ((b-1)*h) A σ l).depth.toNat≤b*h)
    (ok : c.Group i p)
    (normal : Chart.Normal b A (Chart.run b (b^h) ((b-1)*h) A σ l) p) :
    (Chart.run b (b^h) ((b-1)*h) A σ n).depth.toNat≤M*h := by
  have base := c.base
  have le := Chart.run_clock_mono b (b^h) ((b-1)*h) A σ tail.le
  have seg := tail.to_exit
  have endpoint := tail.input tail.le (Nat.le_refl _)
  rw [last] at le seg endpoint
  rw [← endpoint]
  apply bound price late le _ seg ok
  · apply seg.phase (by omega)
    rw [tail.input (Nat.le_refl _) tail.le,
      Int.toNat_of_nonneg (tail.above _ (Nat.le_refl _) tail.le)]
    exact normal
  rw [tail.input (Nat.le_refl _) tail.le]
  exact init

end Classification.General.Radix
