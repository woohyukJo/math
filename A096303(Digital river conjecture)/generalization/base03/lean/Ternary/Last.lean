import Ternary.Window
namespace Ternary

theorem lastBounds (r : Nat) : LastBounds (scale (r+1)) := by
  let k := scale r
  let h := 3^k
  have hk : 1094 ≤ k := by have := scaleLower r; unfold k; omega
  have hh : 16*k+10 < h := linear k (by omega)
  change LastBounds h
  obtain ⟨H,U,⟨f,hf⟩,hb,hle,_,_,hw⟩ := window h (by omega)
  obtain ⟨Q,hq,⟨g,hg⟩⟩ := expBound r
  change 3*Q ≤ h at hq
  change ∀ i, 2*k+2 ≤ g i ∧ g i ≤ Q ∧ ∀ x ≤ g (i+1), F x+3 ≤ g i+s i at hg
  intro y hy i hi hu
  have a := s_le_of_lt_pow (k+1) y.toNat (by
    rw [Nat.pow_succ]; unfold Band at hy; change y.toNat < h*3; omega)
  have b := s_le_of_lt_pow h (-1-y).toNat (by unfold Band at hy; omega)

  have l : -(H:Int)-1 ≤ firstUpdate h y ∧ firstUpdate h y ≤ 2*(h:Int) := by
    unfold firstUpdate
    unfold Band at hy
    split <;> omega
  let lo := fun t => -(f (3^h-1-t) : Int)-1
  let up := fun t => ((2*h+g t : Nat) : Int)
  have st (t : Nat) (ht : i ≤ t) (ht' : t < i+(3^h-1-i)) (z : Int)
      (hl : lo (t+1) ≤ z) (hr : z ≤ up (t+1)) :
      lo t ≤ update (2*h) 1 t z ∧ update (2*h) 1 t z ≤ up t := by
    unfold lo up at *
    let j := 3^h-1-(t+1)
    rw [show 3^h-1-t=j+1 by unfold j; omega]
    change -(f j : Int)-1 ≤ z at hl
    have f1 := hf (j+1)
    have g1 := hg t
    have g2 := hg (t+1)
    have s1 := s_le_of_lt_pow h t (by omega)
    have s2 := s_compl h (t+1) (by omega)
    change s j + s (t+1) = 2*h at s2
    unfold update
    split
    · by_cases hx : z.toNat < 2*h
      · have d := s_le_of_lt_pow (k+1) z.toNat (by rw [Nat.pow_succ]; change z.toNat < h*3; omega)
        omega
      let w := z.toNat-2*h
      have hw' : w ≤ g (t+1) := by unfold w; omega
      have d := s_prefix 2 k w (by change w < h; omega)
      rw [show 2*3^k+w=z.toNat by change 2*h+w=z.toNat; unfold w; omega,small 2 (by decide)] at d
      have u := g1.2.2 _ hw'
      unfold F at u
      unfold w at d u
      omega
    · have u := (hf j).2.2 (-1-z).toNat (by omega)
      unfold F at u
      omega
  have o := (hf (3^h-1-(i+(3^h-1-i)))).1
  have x := barriers (2*h) 1 i (3^h-1-i) lo up (firstUpdate h y)
    (by unfold lo; omega) (by unfold up; omega) st
  have u := (hf (3^h-1-i)).2.1
  have v := (hg i).2.1
  unfold lo up at x
  unfold Within
  omega

end Ternary
