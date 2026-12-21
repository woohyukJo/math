import Classification.Decimal.Bands
namespace Classification.Decimal.GateBound

open Envelope

/-- A common late threshold for the three preceding coefficients. -/
def late (h d : Nat) := (d*10^7+1)*10^(h-8)

theorem heavy {q d : Nat} (lo : d*10^7+1≤q) (hi : q<10^8) : d+1≤D.s q := by
  have split : D.s q=D.s (q/10^7)+D.s (q%10^7) := D.splitDigit q 7
  rw [D.small (q/10^7) (by change _<10;omega)] at split
  by_cases high : d+1≤q/10^7
  · omega
  have := D.s_pos (q%10^7) (by omega)
  omega

theorem size (h : Nat) (hh : 64≤h) :
    let p := (h-18)/2
    3≤p ∧ 2*p+10≤h-8 ∧ 9*h+5≤10^p ∧
      2*10^(p+4)+9*h+6≤10^(h/2) ∧ 10^(h/2)<10^h := by
  intro p
  have hp : 3≤p ∧ h≤2*p+19 ∧ 2*p+10≤h-8 ∧ p+5≤h/2 := by unfold p;omega
  have g : 300*p+600<10^p := Reverse.growth D p (by omega)
  have e : 10^p≤10^(p+4) := D.pow_mono (by omega : p≤p+4)
  have t : 10^(p+5)≤10^(h/2) := D.pow_mono hp.2.2.2
  rw [show 10^(p+5)=10^(p+4)*10 from Nat.pow_succ _ _] at t
  have : 10^(h/2)<10^h := D.powStrict (by omega : h/2<h)
  omega

theorem lateCap {d h i j x y : Nat} (hd : 1≤d ∧ d≤3) (hh : 64≤h)
    (init : x≤9*h+5) (lo : late h d≤i) (hi : j≤10^h)
    (tag : Tagged (2+d) 0 i x) (path : Track (2+d) 0 i x j y) :
    y+9*h+6≤10^(h/2) := by
  let p := (h-18)/2
  let L := 10^(h-8)
  let u := d*10^7+1
  let t := 10^8-u-1
  have range : u<10^8 := by unfold u;omega
  have span : late h d+(t+1)*L=10^h := by
    change u*L+(t+1)*L=10^h
    rw [← Nat.add_mul,show u+(t+1)=10^8 by unfold t;omega]
    unfold L
    rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : 8≤h)]
  obtain ⟨hp,len,base,big,_⟩ := size h hh
  have blocks (s : Nat) (hs : s≤t) :
      Block (2+d) 0 (late h d+s*L) L (0+s*0) (10^p) (2*10^(p+4)) (10^p) := by
    change Block _ _ (u*L+s*L) _ _ _ _ _
    rw [← Nat.add_mul,Nat.mul_zero,Nat.add_zero]
    have q := heavy (show d*10^7+1≤u+s by unfold u;omega)
      (show u+s<10^8 by unfold t at hs;omega)
    apply translate (n:=h-8) (c':=1) (d':=D.s (u+s)-(d+1))
      _ _ (longFloor weak hp len _)
    · rw [D.s_zero];omega
    intro;omega
  have g := concat (R:=0) (by omega) blocks
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at g
  have b := g lo (by omega) (by unfold p;omega) tag path
  unfold p at b;omega

end Classification.Decimal.GateBound
