import Ternary.Window
import Ternary.Stages
namespace Ternary

theorem tailBound {K k e : Nat} (hk : 1094 ≤ k) (hK : 2*3^k-1 ≤ K)
    (hK' : K ≤ 2*3^k) (he : e ≤ 1) (sp : Rev (2*k+2) (3*k)) :
    Segment K e (3^k) (smallerTime k) (near k)
      (fun y => Within (2*k-1) (y-center k)) := by
  obtain ⟨H,V,⟨f,hf⟩,hb,hle,hw,hv,_⟩ := window k hk
  obtain ⟨g,hg⟩ := sp
  let P := 3^k
  let a := smallerTime k
  let D := offset k
  have p : P = 3^(k-1)*3 := by rw [← Nat.pow_succ,show (k-1).succ=k by omega]
  have q : U (2*k-1) < 3^(k-1) := powStrict (by omega)
  have ha : D ≤ a ∧ a < P := by unfold a smallerTime D offset; omega
  have big : 16*k+10 < P := linear k (by omega)
  have init (y : Int) (hy : near k y) :
      -(H:Int)-1 ≤ update K e (P-1) y - center k ∧
        update K e (P-1) y - center k ≤ 2*(k:Int)+2 := by
    have c := s_compl k 0 (by omega)
    rw [Nat.sub_zero,s_zero] at c
    change s (P-1)+0 = 2*k at c
    have b := s_le_of_lt_pow (k+1) (P-1+e) (by rw [Nat.pow_succ]; unfold P at *; omega)
    unfold near center at hy
    unfold update center P at *
    rcases hy with h | h
    · subst y
      rw [if_neg (by decide),show (-1-(-1:Int)).toNat=0 by decide,s_zero]
      omega
    rw [if_pos (by omega : 0 ≤ y)]
    have d := s_le_of_lt_pow (k+1) y.toNat (by rw [Nat.pow_succ]; omega)
    by_cases hx : y.toNat < 2*3^k
    · omega
    let z := y.toNat-2*3^k
    have hz : z ≤ 3*k := by unfold z; omega
    have eq := s_prefix 2 k z (by omega)
    rw [show 2*3^k+z=y.toNat by unfold z; omega,small 2 (by decide)] at eq
    have l := linear (k/4) (by omega)
    have u := s_le_of_lt_pow (k/4) z (by omega)
    unfold z at *
    omega
  let lo := fun t => center k - 1 - f (P-t)
  let up := fun t => center k + g (t-D)
  have st (t : Nat) (ht : a ≤ t) (ht' : t < a+(P-1-a)) (y : Int)
      (hl : lo (t+1) ≤ y) (hr : y ≤ up (t+1)) :
      lo t ≤ update K e t y ∧ update K e t y ≤ up t := by
    unfold lo up at *
    let j := P-(t+1)
    let i := t-D
    rw [show P-t=j+1 by unfold j; omega]
    change center k-1-f j ≤ y at hl
    rw [show t+1-D=i+1 by unfold i; omega] at hr
    have f1 := hf (j+1)
    have f2 := hf j
    have g1 := hg i
    have g2 := hg (i+1)
    have s1 := s_prefix 2 (k-1) i (by unfold i D offset at *; omega)
    rw [show 2*3^(k-1)+i=t by unfold i D offset at *; omega,small 2 (by decide)] at s1
    have s2 := s_compl k t (by change t < P; omega)
    rw [show 3^k-1-t=j by change P-1-t=j; unfold j; omega] at s2
    change _ ∧ _ ≤ center k + g i
    unfold center at *
    change V+1 < P at hv
    change (2*P : Nat) - (1:Int) - f j ≤ y at hl
    change y ≤ ((2*P : Nat) : Int) + g (i+1) at hr
    unfold P at hl hr hv big
    unfold update
    rw [if_pos (by omega : 0 ≤ y)]
    by_cases hx : y.toNat < 2*3^k
    · let w := 2*3^k-1-y.toNat
      have hw' : w ≤ f j := by unfold w; omega
      have d := (doubleBlock k w (by omega)).1
      rw [show 2*3^k-1-w=y.toNat by unfold w; omega] at d
      have u := f2.2.2 _ hw'
      unfold F at u
      unfold w at d u
      omega
    let z := y.toNat-2*3^k
    have hz : z ≤ g (i+1) := by unfold z; omega
    have d := s_prefix 2 k z (by omega)
    rw [show 2*3^k+z=y.toNat by unfold z; omega,small 2 (by decide)] at d
    have u := g1.2.2 _ hz
    unfold F at u
    unfold z at d u
    omega
  change Segment K e P a _ _
  refine ⟨by omega,?_⟩
  intro y hy
  rw [show P-a=P-1-a+1 by omega,run,show a+(P-1-a)=P-1 by omega]
  have h := init y hy
  have b := (hf (P-(a+(P-1-a)))).1
  have c := (hg (a+(P-1-a)-D)).1
  have z := barriers K e a (P-1-a) lo up (update K e (P-1) y) (by unfold lo; omega) (by unfold up; omega) st
  have u := (hf (P-a)).2.1
  have v := (hg (a-D)).2.1
  unfold lo up at z
  unfold Within
  omega

end Ternary
