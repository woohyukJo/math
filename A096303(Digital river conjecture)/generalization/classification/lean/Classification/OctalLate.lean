import Classification.OctalDelay
namespace Classification.Octal.GateBound

open Envelope

/-- A common late threshold for the three preceding coefficients. -/
def late (h d : Nat) := (d*8^7+1)*8^(h-8)

theorem heavy {q d : Nat} (lo : d*8^7+1≤q) (hi : q<8^8) : d+1≤O.s q := by
  have split : O.s q=O.s (q/8^7)+O.s (q%8^7) := O.splitDigit q 7
  rw [O.small (q/8^7) (by change _<8;omega)] at split
  by_cases high : d+1≤q/8^7
  · omega
  have := O.s_pos (q%8^7) (by omega)
  omega

theorem size (h : Nat) (hh : 64≤h) :
    let p := (h-18)/2
    3≤p ∧ 2*p+10≤h-8 ∧ 7*h+5≤8^p ∧
      2*8^(p+4)+7*h+6≤8^(h/2) ∧ 8^(h/2)<8^h := by
  intro p
  have hp : 3≤p ∧ h≤2*p+19 ∧ 2*p+10≤h-8 ∧ p+5≤h/2 := by unfold p;omega
  have g : 300*p+600<8^p := Reverse.growth O p (by omega)
  have e : 8^p≤8^(p+4) := O.pow_mono (by omega : p≤p+4)
  have t : 8^(p+5)≤8^(h/2) := O.pow_mono hp.2.2.2
  rw [show 8^(p+5)=8^(p+4)*8 from Nat.pow_succ _ _] at t
  have : 8^(h/2)<8^h := O.powStrict (by omega : h/2<h)
  omega

variable {a h d i j x y : Nat}

theorem lateCap (ha : a=1 ∨ a=2) (hd : 1≤d ∧ d≤3) (hh : 64≤h)
    (init : x≤7*h+5) (lo : late h d≤i) (hi : j≤8^h)
    (tag : Tagged a (a+d) 0 i x) (path : Track (a+d) 0 i x j y) :
    y+7*h+6≤8^(h/2) := by
  let p := (h-18)/2
  let L := 8^(h-8)
  let u := d*8^7+1
  let t := 8^8-u-1
  have range : u<8^8 := by unfold u;omega
  have span : late h d+(t+1)*L=8^h := by
    change u*L+(t+1)*L=8^h
    rw [← Nat.add_mul,show u+(t+1)=8^8 by unfold t;omega]
    unfold L
    rw [← Nat.pow_add,Nat.add_sub_of_le (by omega : 8≤h)]
  obtain ⟨hp,len,base,big,_⟩ := size h hh
  have blocks (s : Nat) (hs : s≤t) :
      Block a (a+d) 0 (late h d+s*L) L (0+s*0) (8^p) (2*8^(p+4)) (8^p) := by
    change Block _ _ _ (u*L+s*L) _ _ _ _ _
    rw [← Nat.add_mul,Nat.mul_zero,Nat.add_zero]
    have q := heavy (show d*8^7+1≤u+s by unfold u;omega)
      (show u+s<8^8 by unfold t at hs;omega)
    apply translate (n:=h-8) (c':=a-1) (d':=O.s (u+s)-(d+1))
      _ _ (longFloor ha hp len _)
    · rw [O.s_zero];omega
    intro;omega
  have g := concat (R:=0) (by omega) blocks
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at g
  have b := g lo (by omega) (by unfold p;omega) tag path
  unfold p at b;omega

end Classification.Octal.GateBound
