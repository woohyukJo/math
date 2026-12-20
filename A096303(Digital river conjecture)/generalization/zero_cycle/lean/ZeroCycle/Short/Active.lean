import ZeroCycle.Short.Travel
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def Band (h U : Nat) (y : Int) :=
  -1-(U:Int)≤y ∧ 2*y≤2*((D*h:Nat):Int)+h

def Landed (h U x : Nat) :=
  ∃ y, R.Band h U y ∧ R.Reaches (R.drift h) x (R.row h (b+1) 0 y)

theorem land {h U x y : Nat} (r : R.Reaches (R.drift h) x y) (g : R.Landed h U y) :
    R.Landed h U x := by
  obtain ⟨w,h,s⟩ := g
  exact ⟨w,h,R.reachTrans r s⟩

variable {R} {k h H U J : Nat}

theorem Scene.landExit (c : R.Scene k h H U J) {q x : Nat}
    (ph : R.EqD (R.row h b q (R.mirror h x)) 1) (hl : q≤x) (hx : x<b^h) (u : 2*x+b^(h-1)≤2*b^h) :
    R.Landed h U (R.row h b q (R.mirror h x)) := by
  have hh := c.large
  obtain ⟨t,w,lt,ht,a,r,d,e⟩ := R.activeExit (h:=h) (by omega) (R.activePhase ph) hl hx
  have late : J≤t-1 := by
    by_cases early : t≤J
    · have g := c.size.delay
      have p := R.pow_mono (by omega : h-3≤h-1)
      have m := Nat.mul_le_mul (by omega : 4*t ≤ 4*(J+R.startup+5)) (by omega : D*h+1≤D*h+2*D+1)
      rw [Nat.mul_assoc 4,Nat.mul_comm t] at m
      have := R.pow_pos (h-1)
      omega
    omega
  obtain ⟨y,l,v,hr⟩ := c.control R.activePrefix (.inr rfl)
    (t-1) (by omega) (fun _ => late) (R.mirror h w)
    (by unfold mirror;omega) (by unfold mirror;omega)
    (by rw [show t-1+1=t by omega];exact R.reachPhase (by omega) e ph)
  rw [show t-1+1=t by omega,R.shiftBlock] at hr
  exact ⟨y,⟨l,v⟩,R.reachTrans e hr⟩

theorem Scene.activeSmall (c : R.Scene k h H U J) (q : Nat) (hq : q≤1)
    (y : Int) (hl : 0≤y) (hu : 2*y≤2*((D*h:Nat):Int)+h) (ph : R.EqD (R.row h b q y) 1) :
    R.Landed h U (R.row h b q y) := by
  have hh := c.large
  have shape := R.base
  have p := R.pow_mono (by omega : h-1≤h)
  have hd : b^(k+1)=D*h+h := by rw [R.prefixPower,← c.eq]
  have d := R.lowDigits (k+1) y.toNat (by omega)
  rw [Nat.mul_succ] at d
  let z := (R.F y.toNat:Int)+R.s q-(D*h:Nat)-1
  have e : R.Reaches (R.drift h) (R.row h b q y) (R.row h b (q+1) z) :=
    ⟨1,R.rowPositive (by omega) R.activePrefix (by omega) hl (by omega)⟩
  have clean := R.reachPhase (by omega) e ph
  apply R.land e
  have sq := R.small q (by omega)
  by_cases neg : z<0
  · let w := (-1-z).toNat
    rw [← R.shiftRow,show ((b^h:Nat):Int)+z=R.mirror h w by unfold mirror w;omega] at clean ⊢
    have hw : q≤w ∧ w≤D*h := by
      have g := R.activePhase clean
      have a : q≤w := by
        by_cases t : w<q
        · have := g.symm.step (by omega);omega
        omega
      unfold w z at *;omega
    exact c.landExit clean hw.1 (by omega) (by omega)
  have low : 0 ≤ z := by omega
  have up : 2*z≤(h:Int)+2*((D*k:Nat):Int)+2*D := by unfold z F;omega
  have t := R.lowDigits k z.toNat (by rw [← c.eq];omega)
  have sq' := R.small (q+1) (by omega)
  let v := (R.F z.toNat:Int)+R.s (q+1)-(D*h:Nat)-1
  have r : R.Reaches (R.drift h) (R.row h b (q+1) z) (R.row h b (q+1+1) v) :=
    ⟨1,R.rowPositive (by omega) R.activePrefix (by omega) low (by omega)⟩
  have clean' := R.reachPhase (by omega) r clean
  apply R.land r
  have hv : -1-(D*h:Nat)≤v ∧ v≤-1-((q+1:Nat):Int) := by unfold v F;omega
  let w := (-1-v).toNat
  rw [← R.shiftRow,show ((b^h:Nat):Int)+v=R.mirror h w by unfold mirror w;omega] at clean' ⊢
  exact c.landExit clean' (by unfold w;omega) (by unfold w;omega) (by unfold w;omega)

theorem Scene.activeLarge (c : R.Scene k h H U J) (y : Int)
    (hl : (b^(h-1):Nat)≤2*(y+1)) (hy : 0≤y) (hu : y<(b^h:Nat)) (ph : R.EqD (R.row h b 0 y) 1) :
    R.Landed h U (R.row h b 0 y) := by
  let v := (R.mirror h y).toNat
  have e : y=R.mirror h v := by unfold v mirror;omega
  rw [e] at ph ⊢
  exact c.landExit ph (by omega) (by unfold v mirror;omega) (by unfold v mirror;omega)
end ZeroCycle.Short.Radix
