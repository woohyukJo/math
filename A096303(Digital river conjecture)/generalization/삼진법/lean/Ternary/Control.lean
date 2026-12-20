import Ternary.Grid
namespace Ternary

theorem control {h k p b H U J : Nat} (hk : 1094 ≤ k) (eq : h=3^k)
    (hp : s p + b = 2) (hb : b ≤ 1) (z : Size h H U J)
    (hg : ∃ Q, 3*Q ≤ h ∧ Comparison 3 (2*k+2) Q)
    (i : Nat) (hi : i < 3^h) (late : b=1 → J ≤ i)
    (y : Int) (hl : -1-2*(h:Int) ≤ y) (hu : y ≤ 2*(h:Int)) :
    ∃ w, -1-(U:Int) ≤ w ∧ 2*w ≤ 5*h ∧
      Reaches (drift h) (row h p (i+1) y) (row h p (3^h) w) := by
  have hh := linear k (by omega)
  rw [← eq] at hh
  have large := linear h (by omega)
  have flo := z.floor
  have top := z.small
  have le : 3^(h-1) ≤ 3^h := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨Q,hq,⟨g,hg⟩⟩ := hg
  have hf : ∃ f : Nat → Nat, ∀ j, i ≤ j → H ≤ f j ∧ f j ≤ U ∧
      ∀ x ≤ f j, F x+b ≤ f (j+1)+s j := by
    by_cases e : b=1
    · subst b
      obtain ⟨f,hf⟩ := z.late
      exact ⟨f,fun j l => hf j (by have := late rfl; omega)⟩
    have e' : b=0 := by omega
    subst b
    obtain ⟨f,hf⟩ := z.forward
    exact ⟨f,fun j _ => hf j⟩
  obtain ⟨f,hf⟩ := hf
  let lo := fun j => -1-(f j:Int)
  let up := fun j => 2*(h:Int)+g (3^h-(j+1))
  have step (j : Nat) (hj : i ≤ j) (hj' : j+1 < 3^h) (x : Int)
      (l : lo j ≤ x) (u : x ≤ up j) :
      ∃ x', lo (j+1) ≤ x' ∧ x' ≤ up (j+1) ∧
        T (drift h) (row h p (j+1) x) = row h p (j+1+1) x' := by
    unfold lo up at *
    let t := 3^h-1-(j+1)
    have c := s_compl h (j+1) hj'
    change s t + s (j+1) = 2*h at c
    rw [show 3^h-(j+1+1)=t by unfold t; omega]
    rw [show 3^h-(j+1)=t+1 by unfold t; omega] at u
    have a := hf j hj
    have a' := hf (j+1) (by omega)
    have d := hg t
    have d' := hg (t+1)
    by_cases pos : 0 ≤ x
    · refine ⟨_,?_,?_,rowPositive (by omega) hp hj' pos (by omega)⟩
      · omega
      by_cases low : x.toNat < 2*h
      · have r := s_le_of_lt_pow (k+1) x.toNat (by rw [Nat.pow_succ,← eq]; omega)
        unfold F
        omega
      let w := x.toNat-2*h
      have hw : w ≤ g (t+1) := by unfold w; omega
      have e := s_prefix 2 k w (by omega)
      rw [← eq,show 2*h+w=x.toNat by unfold w; omega,small 2 (by decide)] at e
      have r := d.2.2 w hw
      unfold F at *
      unfold w at e r
      omega
    have r := a.2.2 (-1-x).toNat (by omega)
    have s1 := s_le_of_lt_pow h j (by omega)
    refine ⟨_,?_,?_,negRow (by omega) hp (by omega : j < 3^h) (by omega) (by omega : x < 0)⟩
    · omega
    omega
  have aux (n : Nat) (j : Nat) (hj : i ≤ j) (e : j+1+n=3^h)
      (x : Int) (l : lo j ≤ x) (u : x ≤ up j) :
      ∃ w, -1-(U:Int) ≤ w ∧ 2*w ≤ 5*h ∧
        Reaches (drift h) (row h p (j+1) x) (row h p (3^h) w) := by
    induction n generalizing j x with
    | zero =>
      have := hf j hj
      have := hg (3^h-(j+1))
      unfold lo up at *
      exact ⟨x,by omega,by omega,by rw [← e]; exact reaches_refl _ _⟩
    | succ n ih =>
      obtain ⟨x',l',u',he⟩ := step j hj (by omega) x l u
      obtain ⟨w,a,b',r⟩ := ih (j+1) (by omega) (by omega) x' l' u'
      exact ⟨w,a,b',reaches_trans ⟨1,he⟩ r⟩
  have := hf i (by omega)
  exact aux (3^h-(i+1)) i (by omega) (by omega) y (by unfold lo; omega) (by unfold up; omega)

end Ternary
