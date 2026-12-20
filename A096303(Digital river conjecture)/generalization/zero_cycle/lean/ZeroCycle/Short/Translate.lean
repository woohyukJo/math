import ZeroCycle.Short.Ascent
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

structure Neutral (A : Nat) (v : Nat → Nat) : Prop where
  below : ∀ i≤A, v i<A
  flow : ∀ i<A, v (i+1)+(D-2)+R.s i=R.F (v i)
  phase : ∀ i≤A, R.EqD (v i) ((i:Int)-1)

theorem twoBlocks {h x : Nat} (hx : x<2*b^h) :
    R.s ((D-1)*b^h+x) = D-1+R.s x := by
  have d := R.low
  have q := R.base
  by_cases l : x<b^h
  · rw [R.prefixSum _ _ _ l,R.small (D-1) (by omega)]
  have z := R.prefixSum 1 h (x-b^h) (by omega)
  rw [Nat.one_mul,Nat.add_sub_of_le (by omega : b^h≤x),R.small 1 (by omega)] at z
  have e : (D-1)*b^h+b^h=D*b^h := by rw [← Nat.succ_mul,show (D-1).succ=D by omega]
  rw [show (D-1)*b^h+x=D*b^h+(x-b^h) by omega,R.prefixSum D h _ (by omega),R.small D (by omega)]
  omega

theorem translateStep {h A Q L : Nat} (hq : Q=b^(h-1)) (ha : A=D*Q+Q) (hl : L=(D-1)*Q)
    {v : Nat → Nat} (n : R.Neutral A v)
    (i : Nat) (hi : i<A) (l : L≤v i) :
    (v (i+1):Int)-L+R.s i=(R.F (v i-L):Int)+1 := by
  have d := R.low
  have u := n.1 i (by omega)
  have q : L+Q=D*Q := by rw [hl,← Nat.succ_mul,show (D-1).succ=D by omega]
  have g := R.twoBlocks (h:=h-1) (x:=v i-L) (by omega)
  rw [← hq,← hl,Nat.add_sub_of_le l] at g
  have := n.2 i hi
  unfold F at *
  omega

theorem translateAlign {h A Q L : Nat} (hq : Q=b^(h-1)) (hl : L=(D-1)*Q)
    {v : Nat → Nat} (n : R.Neutral A v)
    (i : Nat) (hi : i≤A) (_l : R.startup≤i) :
    R.EqD ((v i:Int)-L) i := by
  have d := R.low
  have p := R.blockPhase (j:=h-1) (by have := R.base;omega : D-1<b)
  rw [← hq,← hl] at p
  obtain ⟨u,t⟩ := p
  obtain ⟨a,e⟩ := n.phase i hi
  exact ⟨a-u-1,by rw [Int.mul_sub,Int.mul_sub,Int.mul_one];omega⟩

theorem belowTranslate {h A Q L : Nat} (hq : Q=b^(h-1)) (ha : A=D*Q+Q)
    (hl : L=(D-1)*Q) (size : R.startup<Q) {v : Nat → Nat} (n : R.Neutral A v)
    (i : Nat) (hi : i≤Q) : v i<L+i := by
  have d := R.low
  have q := R.base
  have t : L+Q=D*Q := by rw [hl,← Nat.succ_mul,show (D-1).succ=D by omega]
  have large : 2*Q<A := by have := Nat.mul_le_mul_right Q d;omega
  let x := fun r => (v r:Int)-L
  by_cases early : L+i≤v i
  · have r := R.translateAlign hq hl n i (by omega) (by unfold startup;omega)
    obtain ⟨w,l,g,z⟩ := R.force (v:=x) (M:=2*Q) (d:=2) (m:=h-1) (by rw [hq])
      (by omega) (by
        intro j _ bnd e
        have c := R.translateStep hq ha hl n j (by omega) (by have := e.1;unfold x at *;omega)
        unfold x
        rwa [show ((v j:Int)-L).toNat=v j-L by omega])
      r (by omega) (by unfold x;omega)
    have := n.1 w (by omega)
    unfold x at z
    omega
  omega
end ZeroCycle.Short.Radix
