import Classification.Seven.Rows.Defs

namespace Classification.Seven.Rows
open Clock

variable {h c i j x y : Nat} {v : Nat → Int}

/-- On clocks Q through 7Q-1 the leading digit of the clock removes
    exactly one unit of the coefficient. -/
private theorem stripClock {n : Nat} (lo : 7^n≤i) (hi : j≤7*7^n)
    (tag : Tagged 4 0 i x) (p : Track 4 0 i x j y) :
    Tagged 3 0 (i-7^n) x ∧ Track 3 0 (i-7^n) x (j-7^n) y := by
  have eq (t z : Nat) (time : 7^n≤t) :
      phase 3 0 (t-7^n) z=phase 4 0 t z := by
    have := power n
    unfold phase;omega
  constructor
  · unfold Tagged
    rw [eq _ _ lo]
    exact tag
  induction p with
  | start => exact .start
  | @step t z w past step changePhase ih =>
    have start := Nat.le_trans lo past.time
    have d := Early.splitPrefix n (by decide : Early.clean 1 6=true)
      (by omega : t-7^n<6*7^n)
    rw [Nat.one_mul,Nat.add_sub_of_le start,show R.s (7^n)=1 from R.powSum n] at d
    rw [← eq t z start,← eq (t+1) w (by omega),show t+1-7^n=t-7^n+1 by omega] at changePhase
    rw [show t+1-7^n=t-7^n+1 by omega]
    exact .step (ih (by omega)) (by omega) changePhase

private theorem extraStep {z : Int} (pos : 0≤v j) (next : 0≤z)
    (eq : z=trial R h c j (v j)) (path : Track c 0 i x j (v j).toNat) :
    Track c 0 i x (j+1) z.toNat := by
  rw [trial,if_pos pos] at eq
  apply Track.step path (by omega)
  have := residue (v j).toNat
  have := residue j
  unfold phase;omega

/-- A negative input or a reset starts a new small portion at the
    following clock. Other steps retain the existing portion. -/
private theorem smallPortion {H : Nat} (g : Flow h c v) (initial : (v i).toNat≤H)
    (enough : 10*h≤H) (time : i≤j) (lim : j≤7^h) (pos : 0≤v j) :
    ∃ k x, i≤k ∧ x≤H ∧ Tagged c 0 k x ∧ Track c 0 k x j (v j).toNat := by
  have hh := g.big
  have coeff := g.coeff
  induction j with
  | zero =>
    exact ⟨0,_,time,by rw [show i=0 by omega] at initial;exact initial,(g.code _ lim).tag pos,.start⟩
  | succ j ih =>
    by_cases start : i=j+1
    · subst i;exact ⟨_,_,time,initial,(g.code _ lim).tag pos,.start⟩
    have fresh (low : (v (j+1)).toNat≤10*h) :
        ∃ k x, i≤k ∧ x≤H ∧ Tagged c 0 k x ∧ Track c 0 k x (j+1) (v (j+1)).toNat :=
      ⟨_,_,time,by omega,(g.code _ lim).tag pos,.start⟩
    by_cases hit : Repeat h c j (v j)
    · apply fresh
      obtain ⟨low,high⟩ := g.reset lim hit
      have grow : 300*(h/6)+600<7^(h/6) := Reverse.growth R _ (by omega)
      have d : R.s (current h c j (v j)).toNat≤6*(h/6) :=
        R.lowDigits (h/6) _ (by change _<7^(h/6);omega)
      rw [g.tick _ lim,trial,if_pos low]
      omega
    have update := g.plain lim hit
    by_cases nonneg : 0≤v j
    · obtain ⟨k,x,lo,sm,tag,p⟩ := ih (by omega) (by omega) nonneg
      exact ⟨k,x,lo,sm,tag,extraStep nonneg pos update p⟩
    apply fresh
    rw [update,trial,if_neg nonneg]
    change (v j+(6*h:Nat)+c-R.s (-1-v j).toNat-R.s (j+1)).toNat≤10*h
    omega

theorem noEarly {h c b i j : Nat} {v : Nat → Int} (g : Flow h c v)
    (cases : (c=2 ∧ b=0) ∨ (c=3 ∧ b=0) ∨ (c=4 ∧ b=1))
    (lo : b*7^(h-1)≤i) (time : i≤j) (bound : j≤(b+2)*7^(h-1)+7^(h-6))
    (small : (v i).toNat≤4*7^(h-3)+7^(h-19)) : ¬Repeat h c j (v j) := by
  have hh := g.big
  have scale : 7^h=7*7^(h-1) := by rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  have extra : 7^(h-6)+1≤7^(h-5) := R.powStrict (by omega : h-6<h-5)
  have cap : 7^(h-5)≤7^(h-1) := R.pow_mono (by omega : h-5≤h-1)
  have big : 300*(h-3)+600<7^(h-3) := Reverse.growth R _ (by omega)
  have room : 300*h+600<7^h := Reverse.growth R _ (by omega)
  have lim : j<7^h := by
    have := Nat.mul_le_mul_right (7^(h-1)) (by omega : b+2≤3)
    omega
  intro hit
  have fit : 6*h+c≤7^h := by have := g.coeff;omega
  have pos := (repeatSmall R fit (g.valid (Nat.le_of_lt lim)) hit).1
  have : 0<7^(h-19) := R.pow_pos _
  obtain ⟨k,x,start,hx,tag,path⟩ :=
    smallPortion g small (by omega) time (Nat.le_of_lt lim) pos
  unfold Repeat at hit
  have q := extraStep pos (by omega : 0≤trial R h c j (v j)) rfl path
  suffices short : (trial R h c j (v j)).toNat<7^h by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Grid.two (by omega) hx (by omega) tag q
  · exact Grid.window (by omega) hx (by omega) tag q
  obtain ⟨a,p⟩ := stripClock (by omega : 7^(h-1)≤k) (by omega) tag q
  exact Grid.window (by omega) hx (by omega) a p

end Classification.Seven.Rows
