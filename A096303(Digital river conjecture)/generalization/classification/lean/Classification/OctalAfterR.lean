import Classification.OctalGridBounds
import Classification.OctalPortion

namespace Classification.Octal.GateBound
open Envelope Clock

variable {h a c u i j x y b : Nat}

theorem shiftOne {m : Nat} (lo : 8^m≤i) (hi : j≤8*8^m)
    (tag : Tagged a (c+1) 0 i x) (path : Track (c+1) 0 i x j y) :
    Tagged a c 0 (i-8^m) x ∧ Track c 0 (i-8^m) x (j-8^m) y := by
  have phaseEq (t z : Nat) (ht : 8^m≤t) :
      Envelope.phase (c+1) 0 t z=Envelope.phase c 0 (t-8^m) z := by
    have := power m
    unfold Envelope.phase;omega
  constructor
  · unfold Tagged at *
    rwa [← phaseEq _ _ lo]
  induction path with
  | start => exact .start
  | @step t v z past le eq ih =>
    have lower := past.time
    have d := sevenClock (m:=m) (t:=t-8^m) (by omega)
    rw [Nat.add_sub_of_le (by omega),show O.s (8^m)=1 from O.powSum m] at d
    rw [phaseEq _ _ (by omega),phaseEq _ v (by omega),
        show t+1-8^m=t-8^m+1 by omega] at eq
    rw [show t+1-8^m=t-8^m+1 by omega]
    exact .step (ih (by omega)) (by omega) eq

/-- A small nonnegative portion starting from R or later cannot
    repeat through the end of the forbidden interval. -/
theorem afterR (ha : a=1 ∨ a=2) (hh : 74≤h)
    (lo : 8^(h-2)≤i) (hi : j≤late h 2) (small : x≤7*h+5)
    (tag : Tagged a (a+2) 0 i x) (path : Track (a+2) 0 i x j y) : y<8^h := by
  let Q := 8^(h-1)
  let R := 8^(h-2)
  have qr : Q=8*R := by
    unfold Q R;rw [← Nat.pow_succ',show (h-2).succ=h-1 by omega]
  have big : 8^h=8*Q := by
    unfold Q;rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have stop : late h 2=2*Q+8^(h-8) := by
    rw [late,Nat.succ_mul, Nat.mul_assoc,← Nat.pow_add,show 7+(h-8)=h-1 by omega]
  have f : x≤8^(h-2-17) := by
    have g : 300*(h-2-17)+600<8^(h-2-17) := Reverse.growth O _ (by omega)
    omega
  have e : 8^(h-2-17)≤8^(h-17) := O.pow_mono (by omega : h-2-17≤h-17)
  have short : 8^(h-17)≤R := O.pow_mono (by omega : h-17≤h-2)
  have b : 8^(h-8)≤8^(h-5) := O.pow_mono (by omega : h-8≤h-5)
  have zero : 0<8^(h-8) := O.pow_pos _
  have g : 8^(h-5)≤R := O.pow_mono (by omega : h-5≤h-2)
  have first : ∀ ⦃t v⦄, t≤Q → Track (a+2) 0 i x t v → v≤7*R+8^(h-2-17) := by
    intro t v time p
    obtain ⟨lab,r⟩ := shiftOne (m:=h-2) lo (by change t≤8*R;omega) tag p
    apply (Grid.seven ha (by omega : 72≤h-2) _ f lab r).1
    change t-R≤7*R;omega
  have second : ∀ ⦃t v⦄, Q≤t → v≤7*R+8^(h-17) →
      Tagged a (a+2) 0 t v → Track (a+2) 0 t v j y → y<8^h := by
    intro t v time start ph p
    obtain ⟨lab,r⟩ := shiftOne (m:=h-1) time (by change j≤8*Q;omega) ph p
    exact Grid.largeEntry ha (by omega : 72≤h)
      (by change j-Q≤Q+8^(h-5);omega) start lab r
  by_cases early : j≤Q
  · have := first early path
    have : 0<R := O.pow_pos _
    omega
  by_cases lateStart : Q≤i
  · exact second lateStart (by omega) tag path
  obtain ⟨v,l,r⟩ := path.cutAt (by omega : i≤Q) (by omega)
  exact second (Nat.le_refl _) (Nat.le_trans (first (Nat.le_refl _) l)
    (Nat.add_le_add_left e _)) (l.tagged tag) r

theorem protectedByRepeat (s : Scene h a 2 u) (hh : 74≤h)
    (lo : 8^(h-2)≤i) (hi : i≤8^(h-1)+1) (rep : RepeatAt h (a+2) u i) :
    Quiet h a u := by
  intro j low high hit
  have time : j<8^h := by
    have q : 8^h=8*8^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
    have stop : late h 2=2*8^(h-1)+8^(h-8) := by
      rw [late,Nat.succ_mul,Nat.mul_assoc,← Nat.pow_add,show 7+(h-8)=h-1 by omega]
    have : 8^(h-8)≤8^(h-1) := O.pow_mono (by omega : h-8≤h-1)
    omega
  obtain ⟨r,w,p,top⟩ := hit
  obtain ⟨k,x,y,l,b,g,tag,path⟩ := portion s rep (by omega : i<j) time p top
  have := afterR s.cycle hh (Nat.le_trans lo l) high b tag (fromPath path)
  omega

end Classification.Octal.GateBound
