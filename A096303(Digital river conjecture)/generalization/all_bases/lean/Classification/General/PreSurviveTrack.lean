import Classification.General.PreSurviveLag

/-!
At every attached clock either the next clock remains attached or
a recovery trial supplies a later attachment. No upper bound on the
trajectory is assumed.
-/
namespace Classification.General.PreSurvive
open WideTrack

def Follows (b : Nat) (g : Int) (lo : Nat) (x : Nat → Int) : Prop :=
  ∀ j, lo ≤ j → 0 ≤ x j → x (j+1) = Chart.positive b g j (x j).toNat

variable {b lo t j : Nat} {g C p : Int} {U x : Nat → Int}

theorem initial (hb : 128 ≤ b) (cost : -(↑(b/4:Nat):Int) ≤ g)
    (large : (buffer b : Int) ≤ x lo) (steps : Follows b g lo x) :
    ∀ j, lo ≤ j → j < clock b → 0 ≤ x j := by
  let L := clock b
  have big : (↑(L*(L+b) : Nat) : Int) ≤ x lo := by unfold buffer at large; unfold L; omega
  have bound (i : Nat) (l : lo ≤ i) (u : i ≤ L) :
      (↑((L-i)*(L+b) : Nat) : Int) ≤ x i := by
    induction i with
    | zero => rw [Nat.sub_zero,show 0=lo by omega]; exact big
    | succ i ih =>
      by_cases first : i+1=lo
      · have := Nat.mul_le_mul_right (L+b) (Nat.sub_le L (i+1))
        rw [← first] at big
        omega
      have prev := ih (by omega) (by omega)
      have step := steps i (by omega) (by omega)
      have price := digits_le_value (by omega : 2 ≤ b) i
      have eq : (L-i)*(L+b) = (L-(i+1))*(L+b)+(L+b) := by
        rw [← Nat.succ_mul,show (L-(i+1)).succ=L-i by omega]
      unfold Chart.positive at step
      omega
  intro i l u
  have := bound i l (Nat.le_of_lt u)
  omega

theorem attached (hb : 128 ≤ b) (cost : -(↑(b/4 : Nat):Int) ≤ C)
    (cap : g ≤ b) (w : Good b C p U)
    (warm : ∀ i, lo ≤ i → i < clock b → 0 ≤ x i)
    (here : lo ≤ j) (track : U j ≤ x j+(g-C)+↑(b^2 : Nat)) : Safe b j (x j) := by
  have size : b ≤ b^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  have := w.lower j
  have low : (j:Int) ≤ x j+↑(clock b : Nat) := by unfold clock; omega
  constructor
  · by_cases short : j < clock b
    · exact warm j here short
    omega
  intro n _
  unfold slack
  omega

theorem phase (hb : 128 ≤ b) (steps : Follows b g lo x)
    (norm : Chart.Normal b g ⟨lo,x lo⟩ p) (order : lo ≤ t)
    (prev : ∀ j, lo ≤ j → j ≤ t → Safe b j (x j)) :
    Chart.Normal b g ⟨t,x t⟩ p := by
  induction t with
  | zero => rwa [show 0=lo by omega]
  | succ t ih =>
    by_cases start : t+1=lo
    · rwa [start]
    have old := ih (by omega) (fun j l u => prev j l (by omega))
    have pos := (prev t (by omega) (by omega)).1
    exact LowerWord.positive_next (by omega) old pos (steps t (by omega) pos)

theorem advance (hb : 128 ≤ b) (cost : -(↑(b/4 : Nat):Int) ≤ C)
    (price : C ≤ g) (cap : g ≤ b) (w : Good b C p U)
    (warm : ∀ i, lo ≤ i → i < clock b → 0 ≤ x i)
    (steps : Follows b g lo x) (norm : Chart.Normal b g ⟨lo,x lo⟩ p)
    (order : lo ≤ t) (prev : ∀ j, lo ≤ j → j ≤ t → Safe b j (x j))
    (track : U t ≤ x t+(g-C)+↑(b^2 : Nat)) :
    ∃ s, t < s ∧ U s ≤ x s+(g-C)+↑(b^2 : Nat) ∧ ∀ j, t < j → j ≤ s → Safe b j (x j) := by
  by_cases next : U (t+1) ≤ x (t+1)+(g-C)+↑(b^2 : Nat)
  · refine ⟨t+1,Nat.lt_succ_self _,next,?_⟩
    intro j l u
    rw [show j=t+1 by omega]
    exact attached hb cost cap w warm (by omega) next
  obtain ⟨k,Y,h⟩ := loss hb cost price cap w (phase hb steps norm order prev)
    (prev t order (Nat.le_refl _)).1 track (fun j l => steps j (by omega)) (by omega)
  have estimate : WideRecover.Estimate b g ((b-1)*k) := by
    intro i j f init span len path
    exact WideReverse.bound hb h.lower (WideRecover.wide_height hb h.order) init span len path
  obtain ⟨s,l,u,over,_⟩ := h.recover estimate
  have := w.upper s
  have := h.before
  exact ⟨s,by omega,by omega, fun j left right => trial_safe h (by omega) (by omega)⟩

theorem all (hb : 128 ≤ b) (cost : -(↑(b/4 : Nat):Int) ≤ C)
    (price : C ≤ g) (cap : g ≤ b) (w : Good b C p U)
    (early : lo ≤ clock b) (large : (buffer b:Int) ≤ x lo)
    (norm : Chart.Normal b g ⟨lo,x lo⟩ p) (steps : Follows b g lo x) :
    ∀ j, lo ≤ j → Safe b j (x j) := by
  have warm := initial hb (by omega : -(↑(b/4 : Nat):Int) ≤ g) large steps
  have init : U lo ≤ x lo+(g-C)+↑(b^2 : Nat) := by
    have := w.upper lo
    unfold buffer at large
    omega
  have reach (n : Nat) : ∃ t, n ≤ t ∧ lo ≤ t ∧ U t ≤ x t+(g-C)+↑(b^2 : Nat) ∧
      ∀ j, lo ≤ j → j ≤ t → Safe b j (x j) := by
    induction n with
    | zero =>
      refine ⟨lo,Nat.zero_le _,Nat.le_refl _,init,?_⟩
      intro j l u
      rw [show j=lo by omega]
      exact attached hb cost cap w warm (Nat.le_refl _) init
    | succ n ih =>
      obtain ⟨t,large,order,track,prev⟩ := ih
      obtain ⟨s,lt,next,extra⟩ := advance hb cost price cap w warm steps norm order prev track
      refine ⟨s,by omega,by omega,next,?_⟩
      intro j l u
      by_cases old : j ≤ t
      · exact prev j l old
      exact extra j (by omega) u
  intro j l
  obtain ⟨_,high,_,_,safe⟩ := reach j
  exact safe j l high

end Classification.General.PreSurvive
