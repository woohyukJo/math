import Classification.General.PreTrackLocal

/-! Waiting below bC. Complement the last d digits of the clock
and d+1 digits of the state. The reverse coefficient is −D−a.
The same lemma handles the fixed remaining distance at the target. -/
namespace Classification.General.PreTrack

def deficit (b C : Nat) (x : Nat → Int) (t : Nat) :=
  (↑(b*C:Nat)-1-x t).toNat

variable {b g a n m C d lo hi t F V : Nat} {p : Int} {x : Nat → Int}

namespace Mission
variable (run : Mission b g a n m p x)
include run

private theorem debt (div : b^d ∣ C) (space : 0 < C) (stop : C ≤ b^n)
    (inCell : C ≤ t+b^d) (lt : t < C)
    (prev : x t < ↑(b*C:Nat)) (next : x (t+1) < ↑(b*C:Nat))
    (near : deficit b C x t < b^(d+1)) :
    deficit b C x (t+1)+digits b (C-1-t)+(b-1)+a ≤
      deficit b C x t+digits b (deficit b C x t) := by
  have hb := run.price.hb
  have big : b^(d+1) ≤ b*C := by
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd space div)
  have pos : 0 ≤ x t := by unfold deficit at near; omega
  have state : b*C-1-deficit b C x t=(x t).toNat := by unfold deficit; omega
  have step := run.steps t (by omega) (by omega)
  rw [PreNext.step,if_pos pos,Chart.positive] at step
  obtain ⟨M,eq⟩ := div
  rw [Nat.mul_comm] at eq
  have nonzero : 0 < M := Nat.pos_of_mul_pos_right (by rwa [← eq] : 0 < M*b^d)
  have value := digits_before_boundary hb nonzero _ _ near
  have pivot : M*b^(d+1)=b*C := by rw [eq,Nat.pow_succ',Nat.mul_left_comm]
  rw [pivot,state,Nat.mul_succ] at value
  have clock := digits_before_boundary hb nonzero d (C-1-t) (by omega)
  rw [← eq,show C-1-(C-1-t)=t by omega] at clock
  unfold deficit at *
  omega

private theorem segment (div : b^d ∣ C) (space : 0 < C) (stop : C ≤ b^n)
    (inCell : C ≤ lo+b^d) (cap : hi ≤ C)
    (before : ∀ t, lo ≤ t → t ≤ C → x t < ↑(b*C:Nat))
    (prior : ∀ t, lo ≤ t → t < hi → deficit b C x t < b^(d+1)) (f : Nat) :
    Reverse.Segment b (-↑(b-1:Nat)-↑a) f (C-hi) (C-lo)
      (fun j => deficit b C x (C-j)) := by
  intro j l u
  let t := C-1-j
  have left : lo ≤ t := by unfold t; omega
  have right : t < hi := by unfold t; omega
  have step := run.debt div space stop (by omega) (by omega)
    (before _ left (by omega)) (before _ (by omega) (by omega)) (prior t left right)
  rw [show C-1-t=j by unfold t; omega] at step
  dsimp only
  rw [show C-(j+1)=t by unfold t; omega,show C-j=t+1 by unfold t; omega]
  exact Or.inr ⟨deficit b C x t,Nat.le_refl _,by omega⟩

theorem held (div : b^d ∣ C) (space : 0 < C) (stop : C ≤ b^n)
    (inCell : C ≤ lo+b^d) (time : lo ≤ C)
    (before : ∀ t, lo ≤ t → t ≤ C → x t < ↑(b*C:Nat))
    (near : deficit b C x lo ≤ F)
    (bound : Reverse.Bounded b (-↑(b-1:Nat)-↑a) F V) (room : V ≤ b^(d+1)) :
    deficit b C x C < V := by
  have all (t : Nat) (l : lo ≤ t) (u : t ≤ C) : deficit b C x t < V := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      have seg := run.segment div space stop inCell u before
        (fun j lj uj => Nat.lt_of_lt_of_le (ih j uj lj (by omega)) room) F
      have peak := bound (by omega : C-t ≤ C-lo) seg (by rwa [Nat.sub_sub_self time])
      rwa [Nat.sub_sub_self u] at peak
  exact all C time (Nat.le_refl _)

end Mission
end Classification.General.PreTrack
