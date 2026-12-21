import Classification.Six.Track

namespace Classification.Six
set_option Elab.async false

/-- A candidate more than 20 below z cannot improve on z itself,
    since every input has at most four base-six digits. -/
private def best (z : Nat) : Nat → Nat
  | 0 => z+dig z
  | n+1 =>
    let v := z-5*(n+1)
    max (best z n) (v+dig v)

private theorem bestBound {x z : Nat} (le : x≤z) (same : x%5=z%5) (small : z≤272) :
    x+R.s x≤best z 4 := by
  have atIndex (n t : Nat) (ht : t≤n) : z-5*t+dig (z-5*t)≤best z n := by
    induction n with
    | zero => rw [show t=0 by omega,best,Nat.mul_zero,Nat.sub_zero];omega
    | succ n ih =>
      rw [best]
      by_cases eq : t=n+1
      · subst t;exact Nat.le_max_right _ _
      exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)
  by_cases close : z≤x+20
  · have g := atIndex 4 ((z-x)/5) (by omega)
    rw [show z-5*((z-x)/5)=x by omega,← digEq x (by omega)] at g
    exact g
  have g := atIndex 4 0 (by decide)
  rw [Nat.mul_zero,Nat.sub_zero] at g
  have : R.s x≤20 := R.lowDigits 4 x (by change x<1296;omega)
  omega

private def ceiling (a c i v : Nat) :=
  if a=1 ∧ c=1 then min (i-1) (max (smallFloor a) v) else max (smallFloor a) v

private def next (a c i q v : Nat) :=
  let t := ceiling a c i v
  best (t-(t+c+q+4*(i+1))%5) 4+c-dig i

private def scan (a c : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,v => decide (v+4≤smallFloor a)
  | n+1,i,q,v => decide (v≤272) && scan a c n (i+1) (2*q%5) (next a c i q v)

private def test (a c : Nat) :=
  scan a c 1296 0 a (smallFloor a) && scan a c 1296 0 (5-a) (smallFloor a)

section
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

private theorem first : test 1 0=true := by decide +kernel
private theorem second : test 2 1=true := by decide +kernel
private theorem third : test 1 1=true := by decide +kernel
end

attribute [local irreducible] scan

variable {a c d i j k x y q : Nat}

/-- Multiplication by three reverses the phase doubling modulo five. -/
private theorem suffix (check : test a c=true) (mode : a=1 ∨ a=2)
    (ph : q=side a i ∨ q+side a i=5) (time : i≤1296) :
    ∃ v, scan a c (1296-i) i q v=true := by
  induction i generalizing q with
  | zero =>
    rw [test,Bool.and_eq_true] at check
    unfold side at ph
    rw [if_pos (by decide)] at ph
    rcases ph with rfl|eq
    · exact ⟨_,check.1⟩
    rw [show q=5-a by omega]
    exact ⟨_,check.2⟩
  | succ i ih =>
    let prev := 3*q%5
    have ok : (prev=side a i ∨ prev+side a i=5) ∧ 2*prev%5=q := by
      unfold prev side
      unfold side at ph
      split at ph <;> split <;> omega
    obtain ⟨v,g⟩ := ih ok.1 (by omega)
    rw [show 1296-i=1296-(i+1)+1 by omega,scan,Bool.and_eq_true,ok.2] at g
    exact ⟨_,g.2⟩

private def Covered (a c k i x : Nat) :=
  ∃ v, scan a c (1296-i) i (phase c 0 i x) v=true ∧
    x≤max (smallFloor a) v ∧ (k<i → x≤v)

private theorem beginAt (check : test a c=true) (tag : Tagged a c 0 i x)
    (time : i≤1296) (low : x≤smallFloor a) : Covered a c i i x := by
  obtain ⟨v,g⟩ := suffix check tag.1 tag.2 time
  exact ⟨v,g,by omega,by omega⟩

private theorem Covered.step (g : Covered a c k i x) (time : i<1296)
    (lag : a=1 ∧ c=1 → x<i) (le : y+R.s i≤x+R.s x+c)
    (upd : phase c 0 (i+1) y=2*phase c 0 i x%5) : Covered a c k (i+1) y := by
  obtain ⟨v,check,low,_⟩ := g
  rw [show 1296-i=1296-(i+1)+1 by omega,scan,Bool.and_eq_true,decide_eq_true_eq] at check
  let t := ceiling a c i v
  have room : x≤t ∧ t≤272 := by
    have : smallFloor a≤110 := by unfold smallFloor;split <;> omega
    unfold t ceiling
    split
    next h => have := lag h;omega
    omega
  let z := t-(t+c+phase c 0 i x+4*(i+1))%5
  have cut : x≤z ∧ x%5=z%5 ∧ z≤272 := by unfold z phase;omega
  have score := bestBound cut.1 cut.2.1 cut.2.2
  have raw : y≤next a c i (phase c 0 i x) v := by
    change y≤best z 4+c-dig i
    rw [← digEq i (by omega)];omega
  unfold Covered
  rw [upd]
  exact ⟨_,check.2,Nat.le_trans raw (Nat.le_max_right _ _),fun _ => raw⟩

private theorem Covered.bound (g : Covered a c i j y) (time : j≤1296) :
    y≤272 ∧ (j=1296 → i<j → y+4≤smallFloor a) := by
  obtain ⟨v,check,low,last⟩ := g
  have : smallFloor a≤110 := by unfold smallFloor;split <;> omega
  by_cases e : j=1296
  · rw [show 1296-j=0 by omega,scan,decide_eq_true_eq] at check
    exact ⟨by omega,fun _ u => by have := last u;omega⟩
  rw [show 1296-j=1296-(j+1)+1 by omega,scan,Bool.and_eq_true,decide_eq_true_eq] at check
  exact ⟨by omega,by omega⟩

private theorem basic (h : Kind a c) (time : j≤1296) (low : x≤smallFloor a)
    (tag : Tagged a c 0 i x) (p : Track c 0 i x j y) : Covered a c i j y := by
  induction p with
  | start =>
    apply beginAt _ tag time low
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact first
    exact second
  | step _ le eq ih => exact (ih (by omega)).step time (by unfold Kind at h;omega) le eq

theorem shiftPhase (le : d%5≤x) :
    phase c d i x=phase c 0 i (x-d%5) := by
  unfold phase;omega

theorem shiftPath (hc : c≤1) (p : Track c d i x j y) (last : d%5≤y) :
    d%5≤x ∧ Track c 0 i (x-d%5) j (y-d%5) := by
  induction p with
  | start => exact ⟨last,.start⟩
  | @step t v w prev le e ih =>
    have below : d%5≤d := Nat.mod_le _ _
    have input : d%5≤v := by have := R.s_self v;omega
    have digits := R.addSmall (v-d%5) (d%5)
    rw [Nat.sub_add_cancel input] at digits
    obtain ⟨bound,path⟩ := ih input
    rw [shiftPhase last,shiftPhase input] at e
    exact ⟨bound,.step path (by omega) e⟩

theorem weak {a c : Nat} (h : Kind a c) (d : Nat) :
    Bound a c d 1296 (smallFloor a) 276 (smallFloor a) := by
  intro i j x y time low tag path
  have size : 60≤smallFloor a ∧ smallFloor a≤110 := by unfold smallFloor;split <;> omega
  by_cases tiny : y<d%5
  · omega
  have order := path.time
  by_cases same : j=i
  · rw [path.same same];omega
  obtain ⟨le,q⟩ := shiftPath (by unfold Kind at h;omega) path (by omega)
  unfold Tagged at tag
  rw [shiftPhase le] at tag
  have b := (basic h time (by omega) tag q).bound time
  exact ⟨by omega,fun last => by have := b.2 last (by omega);omega⟩

theorem lagShort {i x y : Nat} (low : x≤110) (path : Lag i x 1296 y) : y≤110 := by
  suffices follow : ∀ j z, j≤1296 → Lag i x j z → Covered 1 1 i j z by
    obtain ⟨v,check,b,_⟩ := follow 1296 y (Nat.le_refl _) path
    rw [Nat.sub_self,scan,decide_eq_true_eq] at check
    change v+4≤110 at check
    change y≤max 110 v at b
    omega
  intro j z time p
  induction p with
  | start tag => exact beginAt third tag time low
  | step _ lag le eq ih => exact (ih (by omega)).step time (fun _ => lag) le eq

end Classification.Six
