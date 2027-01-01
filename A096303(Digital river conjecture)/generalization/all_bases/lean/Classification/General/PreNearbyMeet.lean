import Classification.General.PreNearbyClock

/-!
A meeting after a fixed number of ordinary steps transfers success
simultaneously at every allowed prefix. Only the discarded bounded
set depends on the distance and number of steps. The new onset factor
is independent of both.
-/
namespace Classification.General.PreNearby
open PreUnitLift

def Near (b K v w : Nat) :=
  v ≤ w+K ∧ w ≤ v+K ∧ v%(b-1)=w%(b-1)

def Meet (b : Nat) (A : Int) (s H v w : Nat) :=
  ∃ t x y, s ≤ t ∧ t ≤ s+H ∧ x s=v ∧ y s=w ∧
    ExactPortion b A s t x ∧ ExactPortion b A s t y ∧ x t=y t

variable {b m n s t H K v w C : Nat} {A a p : Int} {x : Nat → Nat}

theorem drift (hb : 2 ≤ b) (A : Int) (H K : Nat) :
    ∃ V, ∀ v ≥ V, ∀ {s t : Nat} {x : Nat → Nat},
      t ≤ s+H → x s ≤ v+K → ExactPortion b A s t x →
      ∀ j, s ≤ j → j ≤ t → x j ≤ 2*v := by
  obtain ⟨J,room⟩ := affine_pow hb (H*(b-1)) (H*((b-1)*2+A.toNat)+K)
  refine ⟨b^J,?_⟩
  intro v large s t x short init path
  obtain ⟨d,high,left,right⟩ := scaled_power_window hb
    (by decide : 0 < 1) (by rwa [Nat.one_mul] : 1*b^J ≤ v)
  rw [Nat.one_mul] at left right
  let fee := (b-1)*(d+2)+A.toNat
  have bound : H*fee+K ≤ v := by
    unfold fee
    rw [Nat.mul_add (b-1),Nat.add_assoc,Nat.mul_add H,← Nat.mul_assoc,Nat.add_assoc]
    exact Nat.le_trans (Nat.le_of_lt (room d high)) left
  have width : 2*v < b^(d+2) := by
    rw [Nat.pow_succ' (n:=d+1)]
    exact Nat.mul_lt_mul_of_le_of_lt hb right (by omega)
  have enough (j) (low : s ≤ j) (up : j ≤ t) : x j ≤ v+K+(j-s)*fee := by
    induction j with
    | zero => rw [show 0=s by omega]; omega
    | succ j ih =>
      by_cases first : j+1=s
      · rw [first]; omega
      have prev := ih (by omega) (by omega)
      have := Nat.mul_le_mul_right fee (by omega : j-s ≤ H)
      have next := path.growth hb (by omega : s ≤ j) up (by omega : x j < b^(d+2))
      rw [show j+1-s=(j-s)+1 by omega,Nat.succ_mul]
      unfold fee at *
      omega
  intro j l u
  have := enough j l u
  have := Nat.mul_le_mul_right fee (by omega : j-s ≤ H)
  omega

theorem forward (hb : 2 ≤ b) (ord : s ≤ t) (path : ExactPortion b a s t x)
    (good : SuccessAt b a s (x s)) : SuccessAt b a t (x t) := by
  intro N
  obtain ⟨d,high,y,first,run,hit⟩ := good (N+t)
  have stop : t ≤ b^d := by have := pow_grows hb d; omega
  exact ⟨d,by omega,y,(PreTerminal.agree path run first.symm ord stop).symm,
    run.restrict ord (Nat.le_refl _),hit⟩

theorem add_head (hb : 2 ≤ b) (hm : m < b)
    (path : ExactPortion b (a+m) s t x) (small : ∀ j, s ≤ j → j ≤ t → x j < b^n) :
    ExactPortion b a s t (fun j => m*b^n+x j) := by
  intro j l u
  have step := path j l u
  dsimp only
  rw [Chart.positive,digits_prefix hb _ _ _ (small j l (Nat.le_of_lt u)),digits_small hb _ hm]
  unfold Chart.positive at step
  omega

theorem transfer (hb : 2 ≤ b) (hm : m < b) (K H : Nat) (a p : Int) (s C : Nat) :
    ∃ V, ∀ v ≥ V, ∀ w, Near b K v w → Meet b (a+m) s H v w →
      AtClock b a p m s C w → AtClock b a p m s (2*C+2) v := by
  obtain ⟨V,small⟩ := drift hb (a+m) H K
  refine ⟨V+K,?_⟩
  rintro v large w ⟨_,le,same⟩ ⟨t,x,y,ord,short,left,right,lpath,rpath,eq⟩
    good norm n width
  have phase : Chart.Normal b (a+m) ⟨s,w⟩ p := by
    apply Eq.trans _ norm
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show Chart.phase (a+m) ⟨s,↑w⟩-Chart.phase (a+m) ⟨s,↑v⟩=(w:Int)-v by
        simp only [Chart.phase];omega,
      ← Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.ofNat_emod,← Int.ofNat_emod,same]
  rw [Nat.add_mul,Nat.mul_comm 2 C,Nat.mul_assoc] at width
  have size := Nat.mul_le_mul_left C (by omega : w+1 ≤ 2*(v+1))
  have pay := good phase n (by omega)
  have lhs := add_head (a:=a) (n:=n) hb hm lpath (fun j l u => by
    have := small v (by omega) short (by omega) lpath j l u
    omega)
  have rhs := add_head (a:=a) (n:=n) hb hm rpath (fun j l u => by
    have := small v (by omega) short (by omega) rpath j l u
    omega)
  rw [← right] at pay
  have last := forward hb ord rhs pay
  change SuccessAt b a t (m*b^n+y t) at last
  rw [← eq] at last
  rw [← left]
  exact pull hb ord lhs last

end Classification.General.PreNearby
