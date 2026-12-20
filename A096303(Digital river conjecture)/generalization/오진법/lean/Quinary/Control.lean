import Quinary.Grid
namespace Quinary

theorem control {h k p H U J : Nat} {b : Int} (hk : 750 ≤ k) (eq : h=5^k)
    (hp : (s p:Int) + b = 2) (hb : b = -2 ∨ b = 1) (z : Size h H U J)
    (hg : ∃ Q, 2*Q ≤ h ∧ Comparison 8 (4*k+8) Q)
    (i : Nat) (hi : i < 5^h) (late : b=1 → J ≤ i)
    (y : Int) (hl : -1-4*(h:Int) ≤ y) (hu : y ≤ 4*(h:Int)+4) :
    ∃ w, -1-(U:Int) ≤ w ∧ 2*w ≤ 9*h ∧
      Reaches (drift h) (row h p (i+1) y) (row h p (5^h) w) := by
  have hh := linear k (by omega)
  rw [← eq] at hh
  have large := linear h (by omega)
  have flo := z.floor
  have top := z.small
  have le : 5^(h-1) ≤ 5^h := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨Q,hq,⟨g,hg⟩⟩ := hg
  have hf : ∃ f : Nat → Nat → Prop, ∀ j, i ≤ j →
      (∀ x ≤ H, f j x) ∧ (∀ x, f j x → x ≤ U) ∧
      ∀ x, f j x → f (j+1) ((F x:Int)+b-s j).toNat := by
    rcases hb with e|e
    · obtain ⟨f,hf⟩ := z.forward 2
      refine ⟨f,fun j _ => ⟨(hf j (by omega)).1,(hf j (by omega)).2.1,?_⟩⟩
      intro x hx
      rw [show ((F x:Int)+b-s j).toNat=F x+0-(s j+2) by omega]
      exact (hf j (by omega)).2.2 _ hx
    obtain ⟨f,hf⟩ := z.late
    refine ⟨f,?_⟩
    intro j hj
    have l := hf j (by have := late e;omega)
    refine ⟨l.1,l.2.1,?_⟩
    intro x hx
    rw [show ((F x:Int)+b-s j).toNat=F x+1-(s j+0) by omega]
    exact l.2.2 _ hx
  obtain ⟨f,hf⟩ := hf
  let lo := fun j (x : Int) => f j (-1-x).toNat
  let up := fun j => 4*(h:Int)+g (5^h-(j+1))
  have step (j : Nat) (hj : i ≤ j) (hj' : j+1 < 5^h) (x : Int)
      (l : lo j x) (u : x ≤ up j) :
      ∃ x', lo (j+1) x' ∧ x' ≤ up (j+1) ∧
        T (drift h) (row h p (j+1) x) = row h p (j+1+1) x' := by
    unfold lo up at *
    let t := 5^h-1-(j+1)
    have c := s_compl h (j+1) hj'
    change s t + s (j+1) = 4*h at c
    rw [show 5^h-(j+1+1)=t by unfold t; omega]
    rw [show 5^h-(j+1)=t+1 by unfold t; omega] at u
    have a := hf j hj
    have a' := hf (j+1) (by omega)
    have d := hg t
    have d' := hg (t+1)
    by_cases pos : 0 ≤ x
    · refine ⟨_,?_,?_,rowPositive (by omega) hp hj' pos (by omega)⟩
      · apply a'.1; omega
      by_cases low : x.toNat < 4*h
      · have r := s_le_of_lt_pow (k+1) x.toNat (by rw [Nat.pow_succ,← eq]; omega)
        unfold F
        omega
      let w := x.toNat-4*h
      have hw : w ≤ g (t+1) := by unfold w; omega
      have e := s_prefix 4 k w (by omega)
      rw [← eq,show 4*h+w=x.toNat by unfold w; omega,small 4 (by decide)] at e
      have r := d.2.2 w hw
      unfold F at *
      unfold w at e r
      omega
    have hneg := a.2.1 _ l
    have r := a.2.2 _ l
    have s1 := s_le_of_lt_pow h j (by omega)
    refine ⟨_,?_,?_,negRow (by omega) hp (by omega : j < 5^h) (by omega) (by omega : x < 0)⟩
    · rw [show (-1-(-1-((F (-1-x).toNat:Int)+b-s j))).toNat =
          ((F (-1-x).toNat:Int)+b-s j).toNat by omega]
      exact r
    omega
  have aux (n : Nat) (j : Nat) (hj : i ≤ j) (e : j+1+n=5^h)
      (x : Int) (l : lo j x) (u : x ≤ up j) :
      ∃ w, -1-(U:Int) ≤ w ∧ 2*w ≤ 9*h ∧
        Reaches (drift h) (row h p (j+1) x) (row h p (5^h) w) := by
    induction n generalizing j x with
    | zero =>
      have := (hf j hj).2.1 _ l
      have := hg (5^h-(j+1))
      unfold lo up at *
      exact ⟨x,by omega,by omega,by rw [← e]; exact reaches_refl _ _⟩
    | succ n ih =>
      obtain ⟨x',l',u',he⟩ := step j hj (by omega) x l u
      obtain ⟨w,a,b',r⟩ := ih (j+1) (by omega) (by omega) x' l' u'
      exact ⟨w,a,b',reaches_trans ⟨1,he⟩ r⟩
  have := hf i (by omega)
  exact aux (5^h-(i+1)) i (by omega) (by omega) y (by apply this.1; omega) (by unfold up; have := hg (5^h-(i+1)); omega)

end Quinary
