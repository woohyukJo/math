import Classification.General.PreFastCap

/-! Retention after a first hit and the signed launch in the second
cell. The positive path need only be compared until the first
signed observation. -/
namespace Classification.General.PreFast
open Matched

def localHeight (b k : Nat) (x : Nat → Nat) (t : Nat) : Int :=
  ↑(x (b^k+t))-↑(b^(k+1):Nat)

def Band (b k : Nat) (x : Nat → Nat) : Prop :=
  -(3:Int)*↑((b-1)*(k+1):Nat) ≤ 2*localHeight b k x 0 ∧
  localHeight b k x 0 ≤ ↑(PreNext.entry k)

variable {b a g L k t T W : Nat} {d p : Int} {allow : Int → Prop} {x : Nat → Nat}

theorem control (hb : 2 ≤ b) (path : ExactPortion b a 0 (b^k) x) (t : Nat) :
    PreNext.Control b k ((b-1)*(k+1)) t (b^k)
      (fun j => (x j:Int)-↑(b^(k+1):Nat)) := by
  intro j _ lt _
  dsimp only
  have step := path j (Nat.zero_le _) lt
  unfold Chart.positive at step
  have := digits_power_bound hb lt
  rw [Nat.mul_succ]
  constructor
  · intro; omega
  intro low
  have digit := digits_complement hb (k+1) (x j) (by omega)
  rw [Nat.mul_succ] at digit
  rw [show (-1-((x j:Int)-↑(b^(k+1):Nat))).toNat=b^(k+1)-1-x j by omega]
  omega

theorem retained (s : PreNext.Stage b a allow T W k)
    (lower : PreFourth.Lower b a allow (k+1))
    (path : ExactPortion b a 0 (b^k) x) (ok : allow p) (tag : PortionPhase b a 0 (b^k) x p) :
    -(3:Int)*↑((b-1)*(k+1):Nat) ≤ 2*localHeight b k x 0 := by
  rw [localHeight,Nat.add_zero (b^k)]
  by_cases hit : ∃ t < b^k, b^(k+1) ≤ x t
  · obtain ⟨t,lt,high⟩ := hit
    have := s.sizes
    have hold := (control s.hb path t).safe s.hb (s.reverse _ (Nat.le_refl _))
      (by omega) (by omega) (Nat.le_refl _) (Nat.le_of_lt lt) (Nat.le_refl _)
    omega
  have steps : PreNext.Run b (k+1) a (b^k) (fun t => ↑(x t)) := by
    intro t lt
    dsimp only
    rw [PreNext.step,if_pos (by omega),Int.toNat_ofNat]
    exact path t (Nat.zero_le _) lt
  have high (t : Nat) (lt : t < b^k) : (x t:Int) < ↑(b^(k+1):Nat) :=
    Int.ofNat_lt.mpr (Nat.lt_of_not_ge (fun h => hit ⟨t,lt,h⟩))
  have law := lower (m:=k+1) (x:=fun t => ↑(x t)) (Or.inl rfl) ok
    (tag 0 (Nat.le_refl _) (Nat.zero_le _)) (by dsimp only; omega) steps high
  rw [Nat.add_sub_cancel] at law
  dsimp only at law
  omega

theorem band (s : PreNext.Stage b (g+1) allow T W (k+1))
    (upper : Cap b g d allow L k) (lower : PreFourth.Lower b (g+1) allow (k+2))
    (path : ExactPortion b (g+1:Nat) 0 (b^(k+1)) x) (ok : allow p)
    (tag : PortionPhase b (g+1:Nat) 0 (b^(k+1)) x p) (small : 10*x 0 ≤ 3*b^(k+2)) :
    Band b (k+1) x := by
  refine ⟨retained s lower path ok tag,?_⟩
  have := upper.upper path ok tag small (Nat.le_refl _)
  rw [localHeight,Nat.add_zero,show k+1+1=k+2 by omega]
  omega

/-- Subtract a simple prefix through local clock t, including a
possible negative local state. The absolute state is nonnegative. -/
theorem shifted {hi : Nat} (hb : 2 ≤ b) (path : ExactPortion b a (b^k) hi x)
    (time : t < b^k) (live : b^k+t < hi) (small : localHeight b k x t < ↑(b^(k+1):Nat)) :
    localHeight b k x (t+1)=PreNext.step b (k+1) a t (localHeight b k x t) := by
  have clock := digits_prefix hb 1 k t time
  rw [Nat.one_mul,digits_small hb 1 (by omega)] at clock
  have step := path (b^k+t) (by omega) live
  rw [Chart.positive,clock] at step
  let z := localHeight b k x t
  have val : z=↑(x (b^k+t))-↑(b^(k+1):Nat) := rfl
  change z < _ at small
  change ↑(x (b^k+(t+1)))-↑(b^(k+1):Nat)=PreNext.step b (k+1) a t z
  rw [← Nat.add_assoc,PreNext.step]
  split
  · have digit := digits_prefix hb 1 (k+1) z.toNat (by omega)
    rw [Nat.one_mul,show b^(k+1)+z.toNat=x (b^k+t) by omega,
      digits_small hb 1 (by omega)] at digit
    unfold Chart.positive
    omega
  have digit := digits_complement hb (k+1) (-1-z).toNat (by omega)
  rw [show b^(k+1)-1-(-1-z).toNat=x (b^k+t) by omega] at digit
  omega

theorem local_normal (hb : 2 ≤ b) (norm : Chart.Normal b a ⟨b^k,x (b^k)⟩ p) :
    Chart.Normal b a ⟨0,localHeight b k x 0⟩ ((2:Int)^(b^k)*p) := by
  rw [Chart.Normal] at norm ⊢
  simp only [Int.pow_zero,Int.one_mul,localHeight,Nat.add_zero]
  rw [← norm,Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  refine ⟨-↑(b^k:Nat),?_⟩
  rw [Int.mul_neg,← Int.ofNat_mul,Nat.sub_mul,Nat.one_mul,Nat.pow_succ']
  have := Nat.le_mul_of_pos_left (b^k) (by omega : 0 < b)
  simp only [Chart.phase]
  omega

end Classification.General.PreFast
