import Nonary.Track
namespace Nonary
theorem lagEnd {k B : Nat} {v : Nat → Int} (hk : 800 ≤ k) (eq : B=8*9^k)
    (h : Diag v 0 B) (al : ∀ i≤B, Aligned i (v i)) (restart : ∀ i < B, v i < 0 → v (i+1) ≤ 24*(k:Int))
    (hu : ∀ i, 7*9^k ≤ i → i ≤ B → v i < B) :
    144*v B ≤ 143*(B:Int) := by
  let P := 9^k
  have a := linear k (by omega)
  change 64*k+10 < P at a
  change B=8*P at eq
  change ∀ i, 7*P ≤ i → i ≤ B → v i < B at hu
  have below (i : Nat) (hi : 7*P ≤ i) (hb : i ≤ B) : v i < i := by
    by_cases he : (i:Int) ≤ v i
    · obtain ⟨j,l,r,g⟩ := forced (v := v) (m := k) (d := 8) eq (by decide)
        (fun t _ => h t (by omega)) hb (Or.inr (al i hb)) he
      have := hu j (by omega) r
      omega
    omega
  let y := fun i => v (7*P+i)-(7*P:Nat)
  have lag : Lag k y := by
    constructor
    · intro i hi
      change i ≤ P at hi
      have := below (7*P+i) (by omega) (by omega)
      unfold y at *
      omega
    · intro i hi l
      change i < P at hi
      unfold y at *
      rw [← Nat.add_assoc]
      have t := hu (7*P+i) (by omega) (by omega)
      have z := h (7*P+i) (by omega) (by omega) (by omega) t
      let w := (v (7*P+i)-(7*P:Nat)).toNat
      have d := s_prefix 7 k w (by change w<P; unfold w; omega)
      change s (7*P+w)=s 7+s w at d
      rw [show 7*P+w=(v (7*P+i)).toNat by unfold w; omega] at d
      have c := s_prefix 7 k i hi
      change s (7*P+i) = _ at c
      unfold F at *
      unfold w at d
      omega
    case aligned =>
      intro i hi l
      change i ≤ P at hi
      obtain ⟨r,b⟩ := al (7*P+i) (by omega)
      exact Aligned.mod (i := i) (x := v (7*P+i)-(7*P:Nat)) ⟨r,by omega⟩ l
    intro i hi l
    change i < P at hi
    unfold y at *
    rw [← Nat.add_assoc]
    have c := s_prefix 7 k i hi
    rw [small 7 (by decide)] at c
    change s (7*P+i)=7+s i at c
    have t := hu (7*P+i) (by omega) (by omega)
    have u := s_le_of_lt_pow k i hi
    by_cases neg : v (7*P+i)<0
    · have := restart (7*P+i) (by omega) neg
      omega
    have z := h (7*P+i) (by omega) (by omega) (by omega) t
    have b := digitUnder (d := 7) (k := k) (x := (v (7*P+i)).toNat) (by decide)
      (by change _<7*P; omega)
    unfold F at z
    omega
  have z := cap (by omega) lag
  change 18*(v (7*P+P)-(7*P:Nat)) ≤ 17*(P:Int) at z
  rw [show 7*P+P=B by omega] at z
  omega
end Nonary
