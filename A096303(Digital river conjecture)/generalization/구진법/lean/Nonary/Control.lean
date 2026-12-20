import Nonary.Grid
namespace Nonary

theorem control {h k p H U J : Nat} {b : Int} (hk : 800 ≤ k) (eq : h=9^k)
    (hp : (s p:Int) + b = 2) (hb : b = -6 ∨ b = 1) (z : Size h H U J)
    (hg : ∃ Q, 2*Q ≤ h ∧ Comparison 16 (8*k+16) Q)
    (i : Nat) (hi : i < 9^h) (late : b=1 → J ≤ i)
    (y : Int) (hl : -1-8*(h:Int) ≤ y) (hu : y ≤ 8*(h:Int)+8) :
    ∃ w, -1-(U:Int) ≤ w ∧ 2*w ≤ 17*h ∧
      Reaches (drift h) (row h p (i+1) y) (row h p (9^h) w) := by
  have hh := linear k (by omega)
  rw [← eq] at hh
  have large := linear h (by omega)
  have flo := z.floor
  have top := z.small
  have le : 9^(h-1) ≤ 9^h := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨Q,hq,⟨g,hg⟩⟩ := hg
  have hf : ∃ f : Nat → Nat → Prop, ∀ j, i ≤ j →
      (∀ x ≤ H, f j x) ∧ (∀ x, f j x → x ≤ U) ∧
      ∀ x, f j x → f (j+1) ((F x:Int)+b-s j).toNat := by
    rcases hb with e|e
    · obtain ⟨f,hf⟩ := z.forward 6
      refine ⟨f,fun j _ => ⟨(hf j (by omega)).1,(hf j (by omega)).2.1,?_⟩⟩
      intro x hx
      rw [show ((F x:Int)+b-s j).toNat=F x+0-(s j+6) by omega]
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
  let up := fun j => 8*(h:Int)+g (9^h-(j+1))
  have step (j : Nat) (hj : i ≤ j) (hj' : j+1 < 9^h) (x : Int)
      (l : lo j x) (u : x ≤ up j) :
      ∃ x', lo (j+1) x' ∧ x' ≤ up (j+1) ∧
        T (drift h) (row h p (j+1) x) = row h p (j+1+1) x' := by
    unfold lo up at *
    let t := 9^h-1-(j+1)
    have c := s_compl h (j+1) hj'
    change s t + s (j+1) = 8*h at c
    rw [show 9^h-(j+1+1)=t by unfold t; omega]
    rw [show 9^h-(j+1)=t+1 by unfold t; omega] at u
    have a := hf j hj
    have a' := hf (j+1) (by omega)
    have d := hg t
    have d' := hg (t+1)
    by_cases pos : 0 ≤ x
    · refine ⟨_,?_,?_,rowPositive (by omega) hp hj' pos (by omega)⟩
      · apply a'.1; omega
      by_cases low : x.toNat < 8*h
      · have r := s_le_of_lt_pow (k+1) x.toNat (by rw [Nat.pow_succ,← eq]; omega)
        unfold F
        omega
      let w := x.toNat-8*h
      have hw : w ≤ g (t+1) := by unfold w; omega
      have e := s_prefix 8 k w (by omega)
      rw [← eq,show 8*h+w=x.toNat by unfold w; omega,small 8 (by decide)] at e
      have r := d.2.2 w hw
      unfold F at *
      unfold w at e r
      omega
    have hneg := a.2.1 _ l
    have r := a.2.2 _ l
    have s1 := s_le_of_lt_pow h j (by omega)
    refine ⟨_,?_,?_,negRow (by omega) hp (by omega : j < 9^h) (by omega) (by omega : x < 0)⟩
    · rw [show (-1-(-1-((F (-1-x).toNat:Int)+b-s j))).toNat =
          ((F (-1-x).toNat:Int)+b-s j).toNat by omega]
      exact r
    omega
  have aux (n : Nat) (j : Nat) (hj : i ≤ j) (e : j+1+n=9^h)
      (x : Int) (l : lo j x) (u : x ≤ up j) :
      ∃ w, -1-(U:Int) ≤ w ∧ 2*w ≤ 17*h ∧
        Reaches (drift h) (row h p (j+1) x) (row h p (9^h) w) := by
    induction n generalizing j x with
    | zero =>
      have := (hf j hj).2.1 _ l
      have := hg (9^h-(j+1))
      unfold lo up at *
      exact ⟨x,by omega,by omega,by rw [← e]; exact reaches_refl _ _⟩
    | succ n ih =>
      obtain ⟨x',l',u',he⟩ := step j hj (by omega) x l u
      obtain ⟨w,a,b',r⟩ := ih (j+1) (by omega) (by omega) x' l' u'
      exact ⟨w,a,b',reaches_trans ⟨1,he⟩ r⟩
  have := hf i (by omega)
  exact aux (9^h-(i+1)) i (by omega) (by omega) y (by apply this.1; omega) (by unfold up; have := hg (9^h-(i+1)); omega)

end Nonary
