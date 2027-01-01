import Classification.General.RadixCrossRun

/-! A nonincreasing integer potential charges one unit per leading clock digit, regardless of the number of consecutive spatial levels in that group. -/
namespace Classification.General.Radix
namespace Crossing
open Matched

variable {b k h j i m n t r u z w y F K H E L M R Q U W V N d s p q l lo hi : Nat}
  {D A π : Int} {allow : Int → Prop} {x : Nat → Nat}

structure Potential (b : Nat) (D : Int) (allow : Int → Prop) (R : Nat) (φ : Nat → Nat) : Prop where
  anti : ∀ {x y}, x≤y → φ y≤φ x
  cost : ∀ {d n x}, Steps b D allow n d → d≤x → φ x≤φ (x+n)+R

variable {f φ : Nat → Nat}

theorem Profile.total (row : Profile b W M A D allow f) (base : D≤A) (short : W<b)
    (pot : Potential b D allow R φ) :
    φ ((A-D).toNat+W)≤φ ((A-D).toNat+b-1-M)+(M+1)*R := by
  let s := (A-D).toNat
  let endAt := φ (s+b-1-M)
  have go (i : Nat) (first : W≤i) (last : i<b) :
      φ (argument b f s i)≤endAt+(M+1-lead b f i)*R := by
    generalize eq : b-i=k
    induction k using Nat.strongRecOn generalizing i with
    | ind k ih =>
      obtain ⟨n,hi,same,stop⟩ := row.end_of_group first last
      have run := row.constant base first hi same
      have start : lead b f i≤s+i := by
        have := row.nonneg base first last
        unfold s;omega
      have paid := pot.cost (x:=argument b f s i) run (by unfold argument charge s;omega)
      rw [show argument b f s i+n=argument b f s (i+n) by unfold argument;omega] at paid
      have bound : lead b f i≤M := row.early _ first last
      by_cases atEnd : i+n+1=b
      · have high : φ (argument b f s (i+n))≤endAt :=
          pot.anti (by unfold argument;omega : s+b-1-M≤argument b f s (i+n))
        have := Nat.le_mul_of_pos_left R (by omega : 0<M+1-lead b f i)
        omega
      have incr := stop.resolve_left atEnd
      have more : i+n+1<b := by omega
      have cap : lead b f (i+n+1)≤M := row.early _ (by omega) more
      have down := pot.anti
        (by unfold argument;omega : argument b f s (i+n+1)≤argument b f s (i+n))
      have tail := ih (b-(i+n+1)) (by omega) (i+n+1) (by omega) more rfl
      have spend := Nat.mul_le_mul_right R
        (by omega : M+1-lead b f (i+n+1)+1≤M+1-lead b f i)
      rw [Nat.succ_mul] at spend;omega
  have step := go W (Nat.le_refl _) short
  have full := Nat.mul_le_mul_right R (Nat.sub_le (M+1) (lead b f W))
  have := pot.anti (by unfold argument;omega : argument b f s W≤s+W)
  change φ (s+W)≤endAt+(M+1)*R
  omega

theorem Reaches.total (tr : Reaches b W M A allow) (hb : 2≤b)
    (rotate : ∀ k, N≤k → Rotates (b^k) allow) (peak : LinearPeak b D K allow)
    (base : D≤A) (short : W<b) (pot : Potential b D allow R φ) :
    φ ((A-D).toNat+W)≤φ ((A-D).toNat+b-1-M)+(M+1)*R := by
  obtain ⟨_,row⟩ := tr.profile hb rotate peak
  exact row.total base short pot
end Crossing

end Classification.General.Radix
