import Classification.OctalGridStep
namespace Classification.Octal.Grid
open Cell Envelope

/-- Minimum digit sum on a closed interval. At the first quotient
    only the left endpoint matters. All other quotients can drop
    the final digit. -/
def inspect : Nat → Nat → Nat → Nat → Bool
  | 0,l,u,_ => decide (u<l)
  | n+1,l,u,w =>
    decide (u<l) || (decide (w≤dig l) && inspect n (l/8+1) (u/8) w)

theorem inspectSound {l u w t n : Nat} (hu : u<32768)
    (g : inspect n l u w=true) (lo : l≤t) (hi : t≤u) : w≤O.s t := by
  induction n generalizing l u t with
  | zero => rw [inspect,decide_eq_true_eq] at g;omega
  | succ n ih =>
    rw [inspect,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at g
    obtain ⟨e,r⟩ := g.resolve_left (by omega)
    rw [← digEq l (by omega),show O.s l=O.s (l/8)+l%8 from O.s_div _] at e
    rw [show O.s t=O.s (t/8)+t%8 from O.s_div _]
    by_cases first : t/8=l/8
    · rw [first];omega
    have := ih (by omega) r (by omega : l/8+1≤t/8) (by omega)
    omega

def check (X T Y U Z : Nat) :=
  decide (X<Y) && decide (Y<32768) && decide (T≤Z) && decide (Z<32768) &&
  decide (U≤32768) &&
  decide (10020*((quick 5 Z-quick 5 T)*radixSum^12+den^17) <
    989000*radixSum^9*(den^3*(quick 5 Y-quick 5 X))) &&
  (decide (U≤Z) || (decide (dig Y+1≤dig Z) && inspect 6 (Z+1) (U-1) (dig Y+2)))

theorem checked {X T Y U Z : Nat} (g : check X T Y U Z=true) :
    Arrow X T Y U Z := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨⟨⟨⟨⟨lt,lim⟩,beg⟩,cut⟩,upper⟩,price⟩,tail⟩ := g
  refine ⟨lt,by omega,beg,cut,price,?_⟩
  rcases tail with le|⟨digit,range⟩
  · exact .inl le
  right
  unfold Costly
  rw [digEq _ lim,digEq _ cut]
  exact ⟨digit,fun _ lo hi => inspectSound (by omega) range lo (by omega)⟩

abbrev Rows := List (Nat × Nat × Nat)

def certify : Nat → Nat → Nat → Nat → Rows → Bool
  | X,T,F,G,[] => (X==F && T==G)
  | X,T,F,G,(Y,U,Z)::rest => check X T Y U Z && certify Y U F G rest

theorem follow {X T F G a i x k : Nat} {rows : Rows}
    (ha : a=1 ∨ a=2) (hk : 64≤k) (tag : Tagged a (a+1) 0 i x)
    (start : At a k i x X T) (test : certify X T F G rows=true) : At a k i x F G := by
  induction rows generalizing X T with
  | nil =>
    simp only [certify,Bool.and_eq_true,beq_iff_eq] at test
    rw [← test.1,← test.2];exact start
  | cons row rest ih =>
    obtain ⟨Y,U,Z⟩ := row
    rw [certify,Bool.and_eq_true] at test
    exact ih (move ha hk tag start (checked test.1)) test.2

def shortRoute : Rows := [
  (122,128,123),(136,144,137),(192,256,200),(256,512,320),(512,1024,576),
  (576,1536,1088),(640,2048,1600),(704,2560,2112),(768,3072,2624),
  (832,3584,3136),(896,4096,3648),(1024,4160,4112),(1146,4288,4283),
  (1160,4304,4297),(1216,4416,4360),(1280,4608,4480),(1728,5120,4928),
  (2048,5632,5248),(2632,6224,6217),(2688,6336,6280),(3584,7680,7232),
  (4096,32768,8192)]

def highRoute : Rows := [
  (512,16,9),(520,64,24),(576,128,80),(698,256,251),(712,272,265),
  (768,384,328),(776,448,392),(784,512,456),(1024,640,584),
  (1088,1024,704),(1536,1536,1152),(4082,4097,4097)]

theorem shortVerified : certify 0 0 4096 32768 shortRoute=true := by decide +kernel
theorem highVerified : certify 448 0 4082 4097 highRoute=true := by decide +kernel

end Classification.Octal.Grid
