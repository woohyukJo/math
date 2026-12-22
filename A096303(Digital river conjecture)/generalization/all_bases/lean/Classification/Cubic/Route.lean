import Classification.Cubic.Move

namespace Classification.Octal.Cubic
open Envelope Ascend
open Grid (space time slack Rows inspect inspectSound)

def massTest (X T Y U Z : Nat) :=
  decide (X<Y) && decide (Y≤4096) && decide (T≤Z) && decide (Z<32768) &&
  decide (U≤32768) &&
  decide (10004*((quick 5 Z-quick 5 T)*radixSum^12+den^17) <
    1481060*radixSum^9*(den^3*(quick 5 Y-quick 5 X))) &&
  (decide (U≤Z) || (decide (dig Y+2≤dig Z) && inspect 6 (Z+1) (U-1) (dig Y+3)))

theorem checked {X T Y U Z : Nat} (g : massTest X T Y U Z=true) :
    Arrow X T Y U Z := by
  simp only [massTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨⟨⟨⟨⟨lt,lim⟩,beg⟩,cut⟩,upper⟩,price⟩,tail⟩ := g
  refine ⟨lt,lim,beg,cut,price,?_⟩
  rcases tail with le|⟨digit,range⟩
  · exact .inl le
  right
  rw [digEq Y (by omega),digEq Z cut]
  exact ⟨digit,fun _ lo hi => inspectSound (by omega) range lo (by omega)⟩

/-- A zero in the third column denotes a translation by a
    coefficient-two word, with V=U/8-1. -/
def test (X T Y U Z : Nat) :=
  if Z=0 then
    let v := U/8-1
    decide (X<4096) && decide (Y=X+1) && decide (U=8*(v+1)) &&
      decide (8*v≤T) && decide (v<32768) && decide (dig v=dig X+1)
  else massTest X T Y U Z

def verify : Nat → Nat → Rows → Bool
  | X,T,[] => X==3986 && T==8193
  | X,T,(Y,U,Z)::rows => test X T Y U Z && verify Y U rows

def route : Rows := [
  (65,24,0),
  (72,64,32),
  (128,128,110),
  (188,192,190),
  (204,208,206),
  (208,216,210),
  (209,224,0),
  (216,256,232),
  (256,320,283),
  (257,328,0),
  (264,384,336),
  (265,392,0),
  (272,448,400),
  (273,456,0),
  (280,512,464),
  (512,1024,641),
  (513,1032,0),
  (520,1088,1040),
  (576,1536,1154),
  (577,1544,0),
  (584,1600,1552),
  (640,2048,1666),
  (641,2056,0),
  (648,2112,2064),
  (704,2560,2178),
  (705,2568,0),
  (712,2624,2576),
  (768,3072,2690),
  (769,3080,0),
  (776,3136,3088),
  (832,3584,3202),
  (833,3592,0),
  (840,3648,3600),
  (896,4096,3714),
  (1024,4160,4145),
  (1216,4360,4354),
  (1217,4368,0),
  (1280,4480,4433),
  (1352,4608,4561),
  (1600,4800,4753),
  (1672,4928,4881),
  (1728,5120,4994),
  (2048,5632,5312),
  (2944,6592,6546),
  (3072,6720,6681),
  (3144,6848,6801),
  (3200,7168,6914),
  (3584,7680,7489),
  (3986,8193,8193)]

theorem initial : massTest 40 0 64 16 10=true := by decide +kernel
theorem certifiedRoute : verify 64 16 route=true := by decide +kernel

variable {X T Y U Z i x k : Nat}

theorem action (data : DataOK) (hk : 80≤k) (tag : Tagged 1 3 0 i x)
    (start : At k i x X T (8^(k-13))) (step : test X T Y U Z=true) :
    At k i x Y U (8^(k-13)) := by
  by_cases e : Z=0
  · simp only [test,e,if_pos,Bool.and_eq_true,decide_eq_true_eq] at step
    obtain ⟨⟨⟨⟨⟨lim,eq⟩,time⟩,lo⟩,top⟩,cost⟩ := step
    rw [← digEq _ top,← digEq X (by omega)] at cost
    rw [eq,time]
    exact slide hk tag start lim cost lo
  rw [test,if_neg e] at step
  exact move data hk tag start (O.pow_mono (by omega : k-13≤k-9)) (checked step)

theorem follow {rows : Rows} (data : DataOK) (hk : 80≤k) (tag : Tagged 1 3 0 i x)
    (start : At k i x X T (8^(k-13))) (pass : verify X T rows=true) :
    At k i x 3986 8193 (8^(k-13)) := by
  induction rows generalizing X T with
  | nil =>
    simp only [verify,Bool.and_eq_true,beq_iff_eq] at pass
    rw [← pass.1,← pass.2];exact start
  | cons row rest ih =>
    obtain ⟨Y,U,Z⟩ := row
    rw [verify,Bool.and_eq_true] at pass
    exact ih (action data hk tag start pass.1) pass.2

/-- A stronger time window and a quantitative height bound. -/
theorem window {h i j x y : Nat} (data : DataOK) (hh : 88≤h)
    (small : x≤5*8^(h-3)+8^(h-17)) (tag : Tagged 1 3 0 i x) (path : Path 3 i x j y)
    (stop : j≤8193*8^(h-5)) : y≤3986*8^(h-4)+8^(h-21) := by
  let k := h-8
  have hk : 80≤k := by unfold k;omega
  have start : At k i x 40 0 (slack k) := by
    have b : x≤space k 40+slack k := by
      rw [space,slack,show k-9=h-17 by unfold k;omega]
      rw [show h-3=k+4+1 by unfold k;omega,Nat.pow_succ'] at small
      omega
    refine ⟨b,?_⟩
    intro t z p hi
    have := p.order
    rw [time,Nat.zero_mul] at hi
    rw [(fromPath p).same (by omega)];exact b
  have a := move data hk tag start (Nat.le_refl _) (checked initial)
  have last := follow data hk tag a certifiedRoute
  have t : j≤time k 8193 := by
    rw [time,show k+3=h-5 by unfold k;omega];exact stop
  have b := last.2 path t
  rw [space,show k+4=h-4 by unfold k;omega,show k-13=h-21 by unfold k;omega] at b
  exact b

theorem delay {h : Nat} (data : DataOK) (hh : 88≤h) : GateBound.ThirdDelay h := by
  intro i j x y small tag path stop
  have t : GateBound.late h 2≤8193*8^(h-5) := by
    rw [GateBound.late,show h-5=3+(h-8) by omega,Nat.pow_add 8 3]
    have : 0<8^(h-8) := O.pow_pos _
    omega
  have bound := window data hh small tag path (Nat.le_trans stop t)
  have scale : 8^h=4096*8^(h-4) := by
    rw [show (4096:Nat)=8^4 by decide,← Nat.pow_add,show 4+(h-4)=h by omega]
  have : 8^(h-21)≤8^(h-4) := O.pow_mono (by omega : h-21≤h-4)
  have : 0<8^(h-4) := O.pow_pos _
  omega

end Classification.Octal.Cubic
