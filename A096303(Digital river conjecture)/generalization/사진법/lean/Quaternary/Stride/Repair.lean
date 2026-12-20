import Quaternary.Stride.Corner
namespace Quaternary.Stride
open Base

theorem rightZero {k m : Nat} {v : Nat → Nat} (hc : Corner k m v)
    (hk : 6≤k) (hm : 64≤2*m) (n : v (m+2)=2*m) : Restored k m v 2 := by
  have hw : 64≤4^k := by have := powMono hk;omega
  apply rightStep hc hw hm 2 0 0 (by decide) (by decide) (by decide +kernel) n
  intro e
  change v (m+3)=2*m at e
  have r : s 7=4 := by rw [← ds_eq];decide +kernel
  have t : s 9=3 := by rw [← ds_eq];decide +kernel
  obtain ⟨a,b⟩ := hc.right 3 (by omega) 0 (by omega) e (by change s 7 ≤ _;omega)
  change v (m+4)+s 7=2*m+F 0+2 at b
  rw [show F 0=0 by simp [F,s_zero]] at b
  have f : F 1=2 := by rw [F,small 1 (by decide)]
  obtain ⟨c,d⟩ := hc.left 4 (by omega) 1 (by omega) (by omega)
    (by change F 1+s 9≤_;omega)
  change v (m+5)+F 1+s 9=2*m+3*k at d
  exact prev 3 a (prev 4 c (doneAt 5 (by omega) (by omega)))

theorem carryEnd {k m l : Nat} {v f : Nat → Nat} (hk : 1≤k) (hm : 4^k≤2*m)
    (ev : m%2=0) (hc : Corner k m v) (g : Guard k f) (hs : Follows v l) (hl : l≤m)
    (he : Fast m (v m)) (hb : 2*m≤v m+f 0) : Restored k m v 0 := by
  have pw := powMono hk
  by_cases a : 2*m+1≤v m
  · exact doneAt 0 (by omega) a
  let x := 2*m-1-v m
  have xe : v m+1+x=2*m ∧ x%3=0 := by unfold Fast x at *;rw [ev] at he;omega
  have hx : x<f 0 := by omega
  obtain ⟨h2,tiny,after⟩ := g.after x hx xe.2
  have hw := g.width 0 (by omega)
  have hx' := s_le_of_lt_pow k x (by omega)
  have c := small 1 (by decide)
  obtain ⟨a0,b0⟩ := hc.left 0 (by omega) x (by omega) xe.1
    (by change F x+s 1≤_;unfold F;omega)
  change v (m+1)+F x+s 1=2*m+3*k at b0
  apply prev 0 a0
  have hw' := powMono h2
  by_cases h1 : 2*(m+1)+1 ≤ v (m+1)
  · exact doneAt 1 (by omega) h1
  have h3 : 3≤k := by omega
  have big : 64≤4^k := powMono h3
  have cm : 64≤2*m := by omega
  have h := fastStep hs hl he a0
  by_cases e : 2*m≤v (m+1)
  · have eq : v (m+1)=2*m+2 := by
      unfold Fast at h
      rw [show (m+1)%2=1 by omega] at h
      omega
    exact rightStep hc big cm 1 2 3 (by decide) (by decide) (by decide +kernel) eq
      (rightThree hc big cm)
  obtain ⟨hw2,hf,hb2⟩ := after (by omega)
  have c3 := small 3 (by decide)
  obtain ⟨a1,b1⟩ := hc.left 1 (by omega) _ hw2 (by omega) (by change _+s 3≤_;omega)
  change v (m+2)+F (F x-3*k)+s 3=2*m+3*k at b1
  apply prev 1 a1
  by_cases h5 : 2*(m+2)+1 ≤ v (m+2)
  · exact doneAt 2 (by omega) h5
  have h6 : 6≤k := by omega
  have h' := fastStep hs (by omega : l≤m+1) h a1
  change Fast (m+2) (v (m+2)) at h'
  have eq : v (m+2)=2*m ∨ v (m+2)=2*m+3 := by
    unfold Fast at h'
    rw [show (m+2)%2=0 by omega] at h'
    omega
  exact eq.elim (rightZero hc h6 cm) (rightThree hc big cm)

end Quaternary.Stride
