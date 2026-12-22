import Classification.OctalHighGap

namespace Classification.Octal.GateBound
open Ascend Speed Clock Envelope

variable {h u r m x : Nat} {w : Int}

/-- Recover the height 6Q on the local coefficient-four clock. -/
private theorem recoverSix (hm : 4≤m) (near : High.Near m (6*8^m) x) :
    ∃ j y, j≤9 ∧ 6*8^m≤y ∧ Path 4 0 x j y := by
  let B := 6*8^m
  obtain ⟨V,S,b,size,digits,slack⟩ := near
  have big : 4096≤8^m := O.pow_mono hm
  let gain := 7*m-S
  have dec : S+gain=7*m ∧ V<9*gain := by unfold gain;omega
  have db : O.s (B-1)=5+7*m := by
    rw [High.boundaryDigits 6 m (by decide),O.small 5 (by decide)]
  suffices run : ∀ n i z, i+n=9 → B≤z+1+V → B≤z+n*gain →
      ∃ j y, j≤9 ∧ B≤y ∧ Path 4 i z j y from
    run 9 0 x rfl b (by unfold B;omega)
  intro n
  induction n with
  | zero =>
    intro i z time _ low
    rw [Nat.zero_mul] at low
    exact ⟨_,_,by omega,by omega,.refl _ _⟩
  | succ n ih =>
    intro i z time low budget
    by_cases done : B≤z
    · exact ⟨_,_,by omega,done,.refl _ _⟩
    rw [Nat.succ_mul] at budget
    let d := B-1-z
    have le : d≤V := by unfold d;omega
    have e := leftDigits (Nat.dvd_mul_left (8^m) 6) (by omega) (show d<8^m by omega)
    change O.s (B-1-d)+O.s d=O.s (B-1) at e
    rw [show B-1-d=z by unfold d;omega] at e
    have := digits d le
    have : O.s i≤7 := O.lowInclusive (u:=1) (by decide) (by change i≤8;omega)
    let z' := z+O.s z+4-O.s i
    have eq : z'+O.s i=z+O.s z+4 := by unfold z';omega
    obtain ⟨j,y,h,t,p⟩ := ih (i+1) z' (by omega) (by omega) (by omega)
    exact ⟨_,_,h,t,.step eq p⟩

/-- Above 6Q the coefficient is ten until the remaining 2Q is covered. -/
private theorem crossTwo (hm : 3≤m) (near : High.Near (m+1) (6*8^(m+1)) x) :
    ∃ j y, j≤2*8^m ∧ 64*8^m≤y ∧ Path 4 0 x j y := by
  obtain ⟨i,v,lim,high,g⟩ := recoverSix (by omega) near
  let B := 6*8^(m+1)
  obtain ⟨j,y,t,u,path⟩ := Speed.twice (by decide : 8≤10) hm lim (v-B)
  have pos (z : Nat) (lt : z<8*(2*8^m)) : O.s (B+z)=O.s B+O.s z := by
    have sz : z<(8-6%8)*8^(m+1) := by rw [Nat.pow_succ',show 8-6%8=2 by decide];omega
    rw [Early.pref 6 (m+1)];exact Early.prefixRoom sz
  have price : 10+O.s 0=4+O.s B := by
    rw [Early.pref 6 (m+1),O.small 6 (by decide),O.s_zero]
  obtain ⟨l,z,stop,hit,q⟩ := Speed.translate price (by intros;simp [O.s_zero]) pos path t u
  rw [Nat.zero_add,Nat.add_sub_of_le high] at q
  unfold B at hit
  rw [Nat.pow_succ'] at hit
  exact ⟨l,z,by omega,by omega,g.trans q⟩

theorem timingHigh (hh : 80≤h) (s : Scene h 2 3 u)
    (p : Run O h 5 u (8^(h-1)) r w)
    (high : ((6*8^(h-1):Nat):Int)≤w+((35*h:Nat):Int)) :
    ∃ k, 8^(h-1)≤k ∧ k<8^(h-1)+2*8^(h-2) ∧ RepeatAt h 5 u k := by
  let Q := 8^(h-1)
  let R := 8^(h-2)
  have big : 300*(h-1)+600<8^(h-1) := Reverse.growth O _ (by omega)
  have pos : 0≤w := by omega
  have run : Run O h 5 u Q r w.toNat := by rw [Int.toNat_of_nonneg pos];exact p
  have small : w<((8^h:Nat):Int) := runHigh O (fits O s.setup) p
  have QR : Q=8*R := by
    unfold Q R;rw [← Nat.pow_succ',show (h-2).succ=h-1 by omega]
  have pow : 8^h=8*Q := by unfold Q;rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have near := High.allowance (x:=w.toNat) (by omega : 74≤h-1)
    (by rw [Nat.sub_add_cancel (by omega : 1≤h)];omega)
  rw [show h-1=h-2+1 by omega] at near
  obtain ⟨j,y,lim,top,path⟩ := crossTwo (by omega) near
  change 64*R≤y at top
  have hit : 8^h≤y := by omega
  have eq : 4+O.s Q=5+O.s 0 := by rw [show O.s Q=1 from O.powSum _,O.s_zero]
  have clk (t : Nat) (lt : t<2*R) : O.s (Q+t)=O.s Q+O.s t :=
    sevenClock (m:=h-1) (by change t<7*Q;omega)
  obtain ⟨k,z,time,up,q⟩ := Speed.translate eq clk
    (by intro _ _;simp only [Nat.zero_add,O.s_zero]) path lim hit
  rw [Nat.zero_add] at q up
  obtain ⟨l,b,left,highOutput,t,rep⟩ := GateBound.truncate s run q (by omega) up
  have order := t.order
  have step : Q≤l := by
    by_cases short : Q=l+1
    · have same : b=w.toNat := (fromPath t).same short.symm
      omega
    omega
  exact ⟨l,step,by change l<Q+2*R;omega,rep⟩

end Classification.Octal.GateBound
