import Classification.Decimal.Lag.Bound
import Classification.Decimal.Lag.Pivot

namespace Classification.Decimal.Lag
open Clock GateBound Envelope

variable {n u r t x y i j : Nat} {w : Int}

/-- The first alternative records strict lag, the second a gap
    sufficient for the rest of the comparison. -/
def State (n t y : Nat) :=
  (t≤10^n ∧ ∃ i x, x≤9*n+40 ∧ Trail i x t y) ∨
  (∃ i x, 10^n≤i ∧ 40*x≤37*10^n ∧ Tagged 2 0 i x ∧ Track 2 0 i x t y)

theorem State.start (big : 22≤n) (hx : x≤9*n+40) (tag : Tagged 2 0 i x) :
    State n i x := by
  by_cases early : i≤10^n
  · exact .inl ⟨early,i,x,hx,.start tag⟩
  have : 300*n+600<10^n := Reverse.growth D _ (by omega)
  exact .inr ⟨i,x,by omega,by omega,tag,.start⟩

theorem State.step (big : 22≤n) (v : State n i x) (lag : i<10^n → x+2≤i)
    (le : y+D.s i≤x+D.s x+2)
    (update : Envelope.phase 2 0 (i+1) y=2*Envelope.phase 2 0 i x%9) :
    State n (i+1) y := by
  rcases v with ⟨hi,a,b,low,p⟩|⟨a,b,start,gap,tag,p⟩
  · by_cases eq : i=10^n
    · subst i
      have := quarter (by omega) low p
      exact .inr ⟨10^n,x,Nat.le_refl _,by omega,p.last,.step .start le update⟩
    exact .inl ⟨by omega,a,b,low,.step p (lag (by omega)) le update⟩
  exact .inr ⟨a,b,start,gap,tag,.step p le update⟩

theorem State.bound (big : 22≤n) (v : State n (10^(n+1)) y) : y≤10^n+10^(n-1) := by
  rcases v with ⟨hi,_⟩|⟨a,b,start,gap,tag,p⟩
  · have : 10^n<10^(n+1) := D.powStrict (by omega : n<n+1)
    omega
  exact afterGap big start (Nat.le_refl _) gap tag p

theorem update (s : Scene (n+3) 3 u) (lag : Behind n u r)
    (p : Run D (n+3) 5 u (I n+i) r ((B n+x:Nat):Int))
    (time : i<10*10^n) (old : State n i x)
    (eq : trial D (n+3) 5 (I n+i) ((B n+x:Nat):Int)=((B n+y:Nat):Int)) :
    State n (i+1) y := by
  have := s.height
  rw [trial,if_pos (by omega),Int.toNat_ofNat,clockDigits time] at eq
  have sub := D.subadd (B n) x
  have dig := pivotDigits (by omega : 0<5*10^n)
  rw [Nat.add_zero,D.s_zero,Nat.add_zero] at dig
  apply old.step (by omega) (fun a => lag i x a p) (by omega)
  have := residue (B n+x)
  have := residue (B n)
  have := residue i
  unfold Envelope.phase;omega

theorem history (s : Scene (n+3) 3 u) (p : Run D (n+3) 5 u i r w)
    (lag : Behind n u r) (lo : I n≤i) (hi : i≤Q n) (top : B n≤w.toNat) :
    State n (i-I n) (w.toNat-B n) := by
  have hh := s.height
  have grow : 300*n+600<10^n := Reverse.growth D _ (by omega)
  have b : 9*(n+3)+5<B n := by unfold B;omega
  have a : 0<I n := by unfold I;omega
  induction p with
  | init => omega
  | @repeatRow t k v past ok high _ =>
    have cap : trial D (n+3) 5 t v-(10^(n+3):Nat)<((9*(n+3)+5:Nat):Int) :=
      (repeatSmall D (fits D s.setup) ok high).2.2.1
    change B n≤(trial D (n+3) 5 t v-(10^(n+3):Nat)).toNat at top
    omega
  | @advance t k v past ok small ih =>
    let z := trial D (n+3) 5 t v
    change B n≤z.toNat at top
    let y := z.toNat-B n
    have eq : z=((B n+y:Nat):Int) := by unfold y;omega
    have q : Run D (n+3) 5 u (I n+(t+1-I n)) k ((B n+y:Nat):Int) := by
      rw [Nat.add_sub_of_le lo,← eq]
      exact .advance past ok small
    have time : I n≤t := by
      by_cases e : t+1=I n
      · rw [show t+1-I n=0 by omega] at q
        have := lag 0 y (by omega) q;omega
      omega
    change State n (t+1-I n) y
    by_cases prior : B n≤v.toNat
    · have h := ih lag time (by omega) prior
      let x := v.toNat-B n
      have e : v=((B n+x:Nat):Int) := by unfold x;omega
      have g : Run D (n+3) 5 u (I n+(t-I n)) k ((B n+x:Nat):Int) := by
        rw [Nat.add_sub_of_le time,← e];exact past
      rw [show t+1-I n=t-I n+1 by omega]
      exact update s lag g (by unfold Q at hi;unfold I;omega) h
        (by rw [Nat.add_sub_of_le time,← e];exact eq)
    have fit : v<((10^(n+3):Nat):Int) := runHigh D (fits D s.setup) past
    have : D.s v.toNat≤9*(n+3) := D.lowDigits _ _ (by change _<10^(n+3);rw [eqP] at *;omega)
    have cap : z≤(v.toNat:Int)+(9*(n+3):Nat)+5 := by
      unfold z;rw [trial];split
      · omega
      change v+(9*(n+3):Nat)+(5:Nat)-D.s (-1-v).toNat-D.s (t+1)≤_
      omega
    apply State.start (by omega) (by unfold y;omega)
    exact Restart.tagIff.mp (localTag s q)

end Classification.Decimal.Lag
