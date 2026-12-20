import ZeroCycle.Short.Suffix
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

variable {R} {k N c M K e U : Nat}

theorem Setup.tailTime (s : R.Setup k N c M K e U) : N≤(2*D+1)*N ∧ N<R.U K := by
  have p := Nat.le_mul_of_pos_left N (show 0<2*D+1 by omega)
  have := s.time
  omega

theorem Setup.lastDigit (s : R.Setup k N c M K e U) : R.s N=1 := by rw [s.hn,R.powSum]

theorem tailUpdate {s : R.Setup k N c M K e U} {y : Nat → Int} (tr : TraceBounds s y)
    (i j : Nat) (eq : i+j+1=N) (_neg : y (i+1)<M)
    (w : Nat) (hw : (w:Int)=M-1-y (i+1)) (small : w<N) :
    (M:Int)-1-y i=(R.F w:Int)-(R.s j+(c-1):Nat) := by
  have mn := s.bounds
  have c' := s.hc
  have cl := R.dPos
  have h := s.hn
  have g := R.complement k j (by omega)
  rw [show b^k-1-j=i by omega] at g
  have u := R.pairedState (c:=c) s.hn (by omega) (by omega) w (by rw [← s.hm];omega)
  rw [← s.hm,show M-1-w=(y (i+1)).toNat by omega] at u
  have := s.tailTime
  rw [tr.steps i (by omega)]
  unfold update F
  rw [if_pos (by omega : 0≤y (i+1))]
  omega

theorem tailHigh {s : R.Setup k N c M K e U} {y : Nat → Int} (tr : TraceBounds s y)
    (i : Nat) (hi : i<N) (pos : (M:Int)≤y (i+1)) :
    (M:Int)-1-y i ≤ (R.s i:Int)-2 := by
  have := s.bounds
  have t := R.s_pos (y (i+1)).toNat (by omega)
  have := s.tailTime
  rw [tr.steps i (by omega)]
  unfold update
  rw [if_pos (by omega : 0≤y (i+1))]
  omega

theorem tailBound {s : R.Setup k N c M K e U} {y : Nat → Int} (tr : TraceBounds s y)
    {H V : Nat} {flag : Bool} (clock : R.Orbit H V 0 (c-1) 0 flag)
    (floor : D*k+3≤H) (sm : V<N)
    (near : (M:Int)-1-y N=M ∨ (M:Int)-1-y N≤H)
    (t : Nat) (ht : t<N) : (M:Int)-1-y t≤V := by
  obtain ⟨f,hf⟩ := clock
  let w := fun j => ((M:Int)-1-y (N-j)).toNat
  have p := s.tailTime
  have m := s.bounds
  have hl := s.kl
  have ce := s.he
  have d := R.low
  have cl := s.hc
  have h := s.hn
  have aux (j : Nat) (hj : j≤N) : f j (w j) ∨ j=0 ∧ y N= -1 := by
    induction j with
    | zero =>
      rcases near with n|n
      · exact .inr ⟨rfl,by omega⟩
      exact .inl ((hf 0 (by omega)).1 _ (by unfold w;rw [Nat.sub_zero];omega))
    | succ j ih =>
      apply Or.inl
      let i := N-(j+1)
      have eq : i+j+1=N := by unfold i;omega
      have hi : N-j=i+1 := by omega
      have a := hf j (by omega)
      have g := hf (j+1) (by omega)
      have l := R.lowInclusive (x:=i+e) (by have := s.hk;omega : 1≤k) (by omega)
      change f (j+1) ((M:Int)-1-y i).toNat
      rcases ih (by omega) with r|⟨e',u⟩
      · have bnd := a.2.1 _ r
        have t : w j = ((M:Int)-1-y (i+1)).toNat := by unfold w;rw [hi]
        by_cases low : y (i+1)<M
        · have eqw : (w j:Int)=M-1-y (i+1) := by omega
          have he := tailUpdate tr i j eq low _ eqw (by omega)
          by_cases z : (M:Int)-1-y i<0
          · exact g.1 _ (by omega)
          apply a.2.2 _ r
          · intro _
            obtain ⟨u,l⟩ := tr.phase (i+1) (by omega)
            obtain ⟨q,z⟩ := R.digitPhase M
            rw [s.pc] at z
            obtain ⟨n,t⟩ := R.digitPhase N
            rw [s.lastDigit] at t
            exact ⟨q-u-n,by rw [Int.mul_sub,Int.mul_sub];omega⟩
          omega
        have b1 := tailHigh tr i (by omega) (by omega)
        have b2 := R.lowDigits k i (by omega)
        exact g.1 _ (by omega)
      rw [tr.steps _ (by omega),show i+1=N by omega,u]
      unfold update
      rw [if_neg (by decide),show (-1-(-1:Int)).toNat=0 by decide,R.s_zero]
      apply g.1;omega
  have r := (aux (N-t) (by omega)).resolve_right (by omega)
  have u := (hf _ (Nat.zero_le _)).2.1 _ r
  unfold w at u
  rw [show N-(N-t)=t by omega] at u
  omega
end ZeroCycle.Short.Radix
