import Quaternary.Stride.Ordinary
namespace Quaternary.Ordinary

theorem traverse {a h d p b x : Nat} (ha : 4^40≤a) (hh : h=4^a)
    (hp : d+s p=4^h-3*h+b) (hb : b≤4) (hx : 2*x≤7*h) :
    ∃ y, 2*y≤7*h ∧ iter (T d) (4^h) (p*width h+x)=(p+1)*width h+y := by
  have l := linear a (by omega)
  have r := linear h (by omega)
  obtain ⟨Q,hq,g,hg⟩ := seventh a ha
  obtain ⟨H,U,J,z⟩ := sizes h (by omega)
  obtain ⟨u,hu,per⟩ := z.period
  have flo := z.floor
  have top := z.small
  have le := powMono (a:=h-1) (b:=h) (by omega)
  obtain ⟨f,hf⟩ := z.forward b
  have := (hf 0 (by omega)).2.1 H ((hf 0 (by omega)).1 H (by omega))
  let lo := fun j (x : Int) => f j (-1-x).toNat ∧ -x≤((4^h-(j+1):Nat):Int)
  let up := fun j => 3*(h:Int)+g (4^h-(j+1))
  have step (j : Nat) (hj : j+1 < 4^h) (x : Int) (low : lo j x) (high : x ≤ up j) :
      ∃ x', lo (j+1) x' ∧ x' ≤ up (j+1) ∧
        T d (row h p (j+1) x) = row h p (j+1+1) x' := by
    unfold lo up at *
    let t := 4^h-1-(j+1)
    have c := s_compl h (j+1) hj
    change s t + s (j+1) = 3*h at c
    rw [show 4^h-(j+1+1)=t by unfold t;omega]
    rw [show 4^h-(j+1)=t+1 by unfold t;omega] at high low
    have a0 := hf j (by omega)
    have a' := hf (j+1) (by omega)
    have m := hg t
    have n := hg (t+1)
    by_cases pos : 0 ≤ x
    · refine ⟨_,⟨?_,?_⟩,?_,rowPositive (by omega) hp hj pos (by omega)⟩
      · apply a'.1;omega
      · have := s_le_self t;omega
      by_cases sm : x.toNat < 3*h
      · have e := digitUnder (k:=a) (d:=3) (x:=x.toNat) (by decide) (by omega)
        unfold F
        omega
      let w := x.toNat-3*h
      have hw : w ≤ g (t+1) := by unfold w;omega
      have e := s_prefix 3 a w (by omega)
      rw [← hh,show 3*h+w=x.toNat by unfold w;omega,small 3 (by decide)] at e
      have v := m.2.2 w hw
      unfold F at *
      unfold w at e v
      omega
    have hneg := a0.2.1 _ low.1
    have m' := a0.2.2 _ low.1
    have s1 := s_le_of_lt_pow h j (by omega)
    refine ⟨_,⟨?_,?_⟩,?_,negRow (by omega) hp (by omega : j < 4^h) (by omega) (by omega : x < 0)⟩
    · rw [show (-1-(-1-((F (-1-x).toNat:Int)-b-s j))).toNat =
          F (-1-x).toNat+0-(s j+b) by omega]
      exact m'
    · have hnext := a'.2.1 _ m'
      by_cases late : t≤U
      · have e := s_compl h j (by omega)
        rw [show 4^h-1-j=t+1 by unfold t;omega] at e
        have m1 := s_le_of_lt_pow (u+1) (t+1) (by
          rw [Nat.pow_succ]
          have := grows u
          omega)
        have m2 := ds_le (u:=u) (x:=(-1-x).toNat) (by
          by_cases z : u=0
          · rw [z,Nat.pow_zero] at hu;omega
          omega) (by omega)
        unfold F;omega
      omega
    omega
  have aux (j : Nat) (hj : j+1≤4^h) :
      ∃ y, lo j y ∧ y≤up j ∧ iter (T d) (j+1) (p*width h+x)=row h p (j+1) y := by
    induction j with
    | zero =>
      have a0 := hf 0 (by omega)
      have e := hg (4^h-1)
      have t := s_le_of_lt_pow (a+1) x (by rw [Nat.pow_succ];omega)
      have init := rowPositive (q:=0) (by omega) hp (by omega) (y:=x) (by omega) (by omega)
      rw [show row h p 0 x=p*width h+x by unfold row width;rw [Nat.add_zero,Nat.mul_assoc];omega] at init
      refine ⟨_,⟨?_,?_⟩,?_,init⟩
      · apply a0.1;omega
      · omega
      unfold up F
      rw [s_zero,show (x:Int).toNat=x by omega]
      change _ ≤ 3*(h:Int)+g (4^h-1)
      omega
    | succ j ih =>
      obtain ⟨y,l,u,e⟩ := ih (by omega)
      obtain ⟨v,m,n,f⟩ := step j (by omega) y l u
      exact ⟨v,m,n,by rw [iter_succ',e,f]⟩
  obtain ⟨y,l',u',end'⟩ := aux (4^h-1) (by omega)
  unfold lo at l'
  unfold up at u'
  have := hg (4^h-(4^h-1+1))
  rw [show 4^h-1+1=4^h by omega,shiftBlock] at end'
  refine ⟨y.toNat,by omega,?_⟩
  rw [end']
  unfold row width
  rw [Nat.add_zero,Nat.mul_assoc]
  omega
end Quaternary.Ordinary
