import Classification.Passage

namespace Classification.Clock
open ZeroCycle.Short
variable (R : Radix)
local notation "b" => R.b
local notation "D" => R.D

variable {h a u v n m p c j d τ e J : Nat} {l : Nat → Nat}

/-- One physical block contributes one to the residue modulo b-1. -/
theorem blockResidue (k v d : Nat) :
    (b^k+v+d)%(b-1)=(v+(d+1))%(b-1) := by
  have eq := digits_mod R.nontriv (b^k)
  rw [digits_unique R.nontriv R.s_zero R.s_div,R.powSum] at eq
  rw [Nat.add_assoc,← Nat.mod_add_mod,← eq,Nat.mod_add_mod,
      show 1+(v+d)=v+(d+1) by omega]

def Admits (m : Nat) (l : Nat → Nat) (c h a u : Nat) : Prop :=
  u≤b^h+D*h ∧ l ((u+drift R h a)%m)=c ∧ Gate.Doubled b (u+drift R h a)

theorem transport (t : CycleTable m l p) (hm : 0<m) (dvd : m ∣ b-1)
    (s : Setup R h (a+1) u) (input : Admits R m l c h (a+1) u)
    (hn : 0<n) (hv : v≤b^h+D*h) (out : Exit R h (a+1) u n v) :
    Admits R m l c h a v := by
  have inc : drift R h a=drift R h (a+1)+1 := by
    have := fits R s
    unfold drift;omega
  have eq : term b (drift R h (a+1)) u n=b^(h+h)+v :=
    (Gate.termIter R _ _ _).trans out.2
  refine ⟨hv,?_,?_⟩
  · rw [inc,← Nat.mod_mod_of_dvd _ dvd,← blockResidue R (h+h),Nat.mod_mod_of_dvd _ dvd,
      ← eq,t.invariant R.nontriv hm dvd,input.2.1]
  refine ⟨2^(n-1)*(u+drift R h (a+1)),?_⟩
  rw [inc,← blockResidue R (h+h),← eq,shifted R.nontriv,
    ← Nat.mul_assoc,← Nat.pow_succ',show (n-1).succ=n by omega]

/-- Every legitimate input has a first passage in this time range.
    An output estimate can therefore be proved for an arbitrary such witness. -/
def Passes (h a u n v : Nat) : Prop :=
  b^h-1≤n ∧ n≤2*b^h ∧ v≤b^h+D*h ∧ Exit R h a u n v

theorem next (t : CycleTable m l p) (hm : 0<m) (dvd : m ∣ b-1)
    (large : b^R.B≤h) (coeff : a+1≤2*D)
    (input : Admits R m l c h (a+1) u) :
    ∃ n v, Passes R h (a+1) u n v ∧ Admits R m l c h a v := by
  have s : Setup R h (a+1) u := ⟨large,coeff,input.1⟩
  obtain ⟨n,v,hn,lim,hv,g⟩ := passage R s
  have := R.pow_pos R.B
  have := R.grows h
  exact ⟨n,v,⟨hn,lim,hv,g⟩,transport R t hm dvd s input (by omega) hv g⟩

/-- At stage j, I j is the allowed interval or union of intervals.
    I 3 covers the initial band and I 0 is the terminal admission test. -/
structure Stages (m : Nat) (l : Nat → Nat) (c h a d J : Nat)
    (I : Nat → Nat → Prop) : Prop where
  initial : ∀ u, Admits R m l c h (a+3) u → I 3 u
  transfer : ∀ j<3, ∀ u n v, Admits R m l c h (a+(j+1)) u → I (j+1) u →
    Passes R h (a+(j+1)) u n v → Admits R m l c h (a+j) v → I j v
  terminal : ∀ u, Admits R m l c h a u → I 0 u → Gate.Chain R h a d 1 u J

theorem through {I : Nat → Nat → Prop} (t : CycleTable m l p) (hm : 0<m)
    (dvd : m ∣ b-1) (large : b^R.B≤h) (coeff : a+3≤2*D)
    (f : Stages R m l c h a d J I) (hj : j≤3)
    (input : Admits R m l c h (a+j) u) (ok : I j u) :
    Gate.Chain R h a d (j+1) u J := by
  induction j generalizing u with
  | zero => exact f.terminal _ input ok
  | succ j ih =>
    obtain ⟨n,v,hit,admitted⟩ := next R (a:=a+j) t hm dvd large (by omega) input
    have hv := f.transfer j hj u n v input ok hit admitted
    rw [Gate.Chain]
    exact ⟨v,hit.2.2.2.1,ih (by omega) admitted hv⟩

theorem blocks (t : CycleTable m l p) (hm : 0<m) (dvd : m ∣ b-1)
    (coeff : a+3≤2*D)
    (runs : ∀ K, ∃ h d τ J I, K≤h ∧ Gate.Placement R e h a d τ ∧
      Stages R m l c h a d J I) :
    Gate.FourBlocks R e a m l c := by
  intro n
  obtain ⟨h,d,τ,J,I,hn,spec,f⟩ := runs (n+b^R.B)
  refine ⟨h,d,τ,J,by omega,spec,?_⟩
  intro u hu lz db
  have input : Admits R m l c h (a+3) u := ⟨hu,lz,db⟩
  exact through R t hm dvd (by omega) coeff f (by decide : 3≤3) input (f.initial _ input)

end Classification.Clock
