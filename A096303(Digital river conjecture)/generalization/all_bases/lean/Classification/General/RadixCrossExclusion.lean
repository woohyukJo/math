import Classification.General.RadixCrossEnvelope

/-! A finite, purely integer harmonic test. The lower profile can be proved by separate mass inequalities. The cutoff tests involve no limits or real logarithms. -/
namespace Classification.General.Radix
namespace Crossing
open Matched

variable {b k h j i m n t r u z w y F K H E L M R Q U W V N d s p q l lo hi : Nat}
  {D A π : Int} {allow : Int → Prop} {x : Nat → Nat}

variable {τ : Nat → Nat}

variable {σ : Nat → Nat}

structure Lower (b : Nat) (D : Int) (allow : Int → Prop) (L q : Nat) (σ : Nat → Nat) : Prop where
  start : σ 0=0
  mono : ∀ i, σ i≤σ (i+1)
  cap : ∀ i≤q, σ i≤L
  block : ∀ i<q, ∀ d<σ (i+1), ∀ v≤σ (i+1)-σ i, ¬Reaches b 0 v (D+↑d) allow

theorem Lower.bound (src : Lower b D allow L q σ) (law : Knots b D allow L τ)
    (i : Nat) (le : i≤q) : σ i≤τ i := by
  induction i with
  | zero => rw [src.start];omega
  | succ i ih =>
    have := ih (by omega)
    apply Nat.le_of_not_gt;intro bad
    obtain ⟨v,y,hit,eq,cap⟩ :=
      law.witness (i:=i) (Nat.lt_of_lt_of_le bad (src.cap _ le))
    exact src.block i le _ bad v (by omega) hit

def firstCap (σ : Nat → Nat) (R E : Nat) :=
  min ((E+2*R)/2) (E-σ 1*R)

def Breaks (σ : Nat → Nat) (R q j E : Nat) :=
  R*E+tailSum R j*firstCap σ R E+j*(R*(2*R)) <
    R*total σ R q (j+1)+tailSum R j*(2*R)

theorem Lower.reject (src : Lower b D allow L q σ) (law : Knots b D allow L τ)
    (scale : Scale q R) (fit : j+1≤q) (input : Budget τ R q)
    (start : value τ R q 0≤E) (gap : Breaks σ R q j E) : False := by
  have le := src.bound law
  have pos : 0<q := by omega
  have estimate := law.harmonic scale input fit
  have order := total_order scale src.mono law.step le (by omega : 1≤j+1) fit
  have one : value τ R q 1≤firstCap σ R E := by
    have := law.half input pos
    have := law.first (R:=R) pos
    have := Nat.mul_le_mul_right R (le 1 pos)
    unfold firstCap;omega
  have := Nat.mul_le_mul_left (tailSum R j) one
  have := Nat.mul_le_mul_left R order
  have := Nat.mul_le_mul_left R start
  unfold Breaks at gap;omega

theorem Lower.excludes (src : Lower b D allow L q σ)
    (scale : Scale q R) (fit : j+1≤q) (hb : 2≤b)
    (rotate : ∀ k, N≤k → Rotates (b^k) allow) (peak : LinearPeak b D K allow)
    (base : D≤A) (short : W<b) (cap : L+2≤b) (outer : L+M+1≤(A-D).toNat+b)
    (entry : ((A-D).toNat+W+M+1)*R≤E) (gap : Breaks σ R q j E) :
    ¬Reaches b W M A allow := by
  intro hit
  have law := knots b D allow L
  exact src.reject law scale fit (law.next_bound hb rotate peak cap R q)
    (Nat.le_trans (law.origin hit hb rotate peak base short outer R q) entry) gap

theorem Lower.delay (src : Lower b D allow L q σ)
    (scale : Scale q R) (fit : j+1≤q) (hb : 2≤b)
    (rotate : ∀ k, N≤k → Rotates (b^k) allow) (peak : LinearPeak b D K allow)
    (base : D≤A) (short : W<b) (cap : L+2≤b) (outer : L+M+1≤(A-D).toNat+b)
    (entry : ((A-D).toNat+W+M+1)*R≤E) (gap : Breaks σ R q j E) :
    ∃ H, ∀ h≥H, SiteTiming.Delay b A allow W M h (h^3+1) :=
  Classical.byContradiction fun bad =>
    src.excludes scale fit hb rotate peak base short cap outer entry gap (reaches_of_no_delay hb bad)
end Crossing

end Classification.General.Radix
