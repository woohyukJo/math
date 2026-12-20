import Quaternary.Stride.Repeat
namespace Quaternary.Stride

theorem localReverse (r : Nat) {h : Nat} (hh : h=4^(scale r)) : Comparison 0 (4*h) (5*h) := by
  obtain ⟨Q,q,f,hf⟩ := expBound r
  have a := scaleLower r
  have b := linear (scale r) (by omega)
  refine ⟨fun i => 4*h+f i,?_⟩
  intro i
  dsimp only
  refine ⟨by omega,by have := (hf i).2.1;omega,?_⟩
  intro x hx
  have := (hf i).1
  by_cases u : x<4*h
  · have := s_le_of_lt_pow (scale r+1) x (by rw [Nat.pow_succ];omega)
    unfold F;omega
  have := (hf (i+1)).2.1
  have t := s_prefix 4 (scale r) (x-4*h) (by omega)
  rw [show 4*4^(scale r)+(x-4*h)=x by omega,show s 4=1 from powSum 1] at t
  have l := (hf i).2.2 (x-4*h) (by omega)
  unfold F at *
  omega

structure Limits (h B : Nat) (ok : Nat → Int → Prop) : Prop where
  start : ∀ q≤B, ∀ y, (q=0 → 0≤y) → -(4*h:Int)≤y → y≤(4*h:Int) → ok q y
  small : ∀ q≤B, ∀ y, ok q y → Within (K h) y
  step : ∀ q<B, ∀ y, ok q y → Chi (B-q) y →
    ok (q+1) (update (K h) 1 (B-1-q) y)

theorem limits (r : Nat) {h B : Nat} (hh : h=4^(scale r)) (hb : B=L h) :
    ∃ ok, Limits h B ok := by
  have hs := scaleLower r
  have := grows (scale r)
  have m : 250≤h := by omega
  have g := gridSize m
  obtain ⟨f,hf⟩ := localReverse r hh
  obtain ⟨H,X,J,sz⟩ := sizes h m
  obtain ⟨_,a,ha⟩ := sz.forward 1 (by decide) 0
  have u := sz.floor
  obtain ⟨p,x,_,_,w⟩ := sz.period
  have v : X+1≤W (K h) := by
    have t := powStrict (a:=p) (b:=2*(3*h-2)/27) (by omega)
    unfold W K;omega
  have t := (ha 0 (by omega)).2.1 _ ((ha 0 (by omega)).1 H (by omega))
  refine ⟨fun q y => (q=0 → 0≤y) ∧ y≤(f (B-q):Int) ∧ (y<0 → a (q-1) (-1-y).toNat),?_,?_,?_⟩
  · intro q _ y n l r
    have := (hf (B-q)).1
    exact ⟨n,by omega,fun _ => (ha _ (by omega)).1 _ (by omega)⟩
  · intro q _ y h
    have := (hf (B-q)).2.1
    unfold Within
    by_cases n : y<0
    · have := (ha _ (by omega)).2.1 _ (h.2.2 n)
      omega
    omega
  intro q l y ok ph
  let i := B-1-q
  have e : i+1=B-q := by unfold i;omega
  have d := hf i
  have lim := (hf (i+1)).2.1
  rw [e] at lim
  have pos := (hf (i+1)).1
  refine ⟨by omega,?_⟩
  change update (K h) 1 i y≤(f (B-(q+1)):Int) ∧ _
  rw [show B-(q+1)=i by unfold i;omega]
  by_cases z : 0≤y
  · have c := d.2.2 y.toNat (by rw [e];omega)
    have s := comp (by omega : 1≤h) (i:=q) (by omega)
    rw [← hb] at s
    unfold F at c
    refine ⟨by unfold update;rw [if_pos z];omega,?_⟩
    intro _
    apply (ha _ (by omega)).1
    unfold update
    rw [if_pos z]
    omega
  constructor
  · unfold update K
    rw [if_neg z]
    omega
  intro _
  by_cases b : q=0
  · omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b
  have sc : Slow j (-1-y).toNat := by
    have ev := evenL (by omega : 1≤h)
    unfold Slow Chi at *
    rw [show (B-j.succ)%2=1-j%2 by omega] at ph
    by_cases t : j%2=0 <;> omega
  have b := (ha j (by omega)).2.2.1 _ (ok.2.2 (by omega)) (fun _ => sc)
  have c := mirrorStep (i:=j) (y:=y) m hb l (by omega)
  rw [show (-1-update (K h) 1 (B-1-j.succ) y).toNat=F (-1-y).toNat+1-(rho j+0) by change -1-update (K h) 1 (B-1-j.succ) y=_ at c;omega]
  exact b
end Quaternary.Stride
