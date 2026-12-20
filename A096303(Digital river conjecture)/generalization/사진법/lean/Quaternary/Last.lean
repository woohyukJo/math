import Quaternary.Rows
import Quaternary.Excess
namespace Quaternary

theorem lastBounds (r : Nat) : LastBounds (scale (r+1)) := by
  let k := scale r
  let h := 4^k
  have hk : 250 ≤ k := by have := scaleLower r;unfold k;omega
  have hh : 16*k+10 < h := linear k (by omega)
  change LastBounds h
  obtain ⟨H,V,fw,hb,hle,_,_,hw⟩ := window h (by omega)
  obtain ⟨f,hf⟩ := fw 0
  obtain ⟨Q,hq,⟨g,hg⟩⟩ := expBound r
  change 2*Q ≤ h at hq
  change ∀ i, 3*k+6 ≤ g i ∧ g i ≤ Q ∧ ∀ x ≤ g (i+1), F x+6 ≤ g i+s i at hg
  intro y hy i _ hu
  have a := s_le_of_lt_pow (k+1) y.toNat (by
    rw [Nat.pow_succ]; unfold Band at hy; change y.toNat < h*4; omega)
  have b := s_le_of_lt_pow h (-1-y).toNat (by unfold Band at hy; omega)
  have l : -(H:Int)-1 ≤ firstUpdate h y ∧ firstUpdate h y ≤ 3*(h:Int) := by
    unfold firstUpdate
    unfold Band at hy
    split <;> omega
  let A := 4^h-1
  let z := firstUpdate h y
  have both (n t : Nat) (ht : t+n=A) :
      let x := run (3*h) 1 t n z
      x ≤ ((3*h:Nat):Int)+g t ∧ f n (-1-x).toNat := by
    induction n generalizing t with
    | zero =>
      rw [run]
      unfold z
      exact ⟨by omega,(hf 0 (by omega)).1 _ (by omega)⟩
    | succ n ih =>
      have prev := ih (t+1) (by omega)
      dsimp only at prev
      let u := run (3*h) 1 (t+1) n z
      have e : run (3*h) 1 t (n+1) z = update (3*h) 1 t u := by
        rw [Nat.add_comm n 1,splitRun,run,run,Nat.add_zero]
      rw [e]
      have v := prev.1
      change u ≤ ((3*h:Nat):Int)+g (t+1) at v
      have w := (hf n (by omega)).2.2 _ prev.2
      change f (n+1) (F (-1-u).toNat+0-(s n+0)) at w
      have t1 := hg t
      have t2 := hg (t+1)
      have d := s_le_of_lt_pow h t (by unfold A at *;omega)
      have c := s_compl h (t+1) (by unfold A at *;omega)
      rw [show 4^h-1-(t+1)=n by unfold A at *;omega] at c
      dsimp only
      constructor
      · apply posBound (k := k) (P := h) rfl rfl (Nat.le_refl _) (by omega) t1.1
        intro x hx e'
        have := t1.2.2 x (by omega)
        omega
      unfold update
      split
      · apply (hf (n+1) (by omega)).1
        omega
      rw [show (-1-(u+(3*h:Nat)-s (-1-u).toNat-s (t+1))).toNat =
        F (-1-u).toNat+0-(s n+0) by unfold F;omega]
      exact w
  have r' := both (4^h-1-i) i (by unfold A;omega)
  have u := (hf _ (Nat.zero_le _)).2.1 _ r'.2
  have v := (hg i).2.1
  dsimp only at r' u
  unfold z at r' u
  unfold Within
  omega
end Quaternary
