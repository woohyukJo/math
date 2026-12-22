import Classification.OctalOne

namespace Classification.Octal.Third
open Ascend Envelope

def Avoid (T i x : Nat) := ∀ C, 64 ∣ C → C≤T →
    ∀ t v, t≤C → Path 1 i x t v → v<C

def Slow (n H : Nat) := ∀ i x y, x≤H → Tagged 1 1 0 i x →
    Path 1 i x (8^n) y → Avoid (8^n) i x → 2*y≤8^n

variable {n i x j y B k z H : Nat}

theorem restrict {T U : Nat} (avoid : Avoid T i x) (le : U≤T) : Avoid U i x :=
  fun C d t => avoid C d (Nat.le_trans t le)

theorem lifted (div : 8^n ∣ B) (hn : 2≤n)
    (avoid : Avoid (B+8^n) i x) (hit : Path 1 i x (B+k) (B+z))
    (p : Path 1 k z j y) (stop : j≤8^n) :
    Path 1 i x (B+j) (B+y) := by
  have d : 64 ∣ 8^n := Nat.pow_dvd_pow 8 hn
  induction p with
  | refl => exact hit
  | @step t v w a b e rest ih =>
    have := rest.order
    have cap := avoid _ (Nat.dvd_add (Nat.dvd_trans d div) d) (Nat.le_refl _) _ _ (by omega) hit
    have clock := Speed.prefixDigits div (by omega : t<8^n)
    have pos := Speed.prefixDigits div (by omega : v<8^n)
    have step : B+w+O.s (B+t)=B+v+O.s (B+v)+1 := by omega
    exact ih (hit.trans (.step step (.refl _ _))) stop

theorem inheritAvoid (div : 8^n ∣ B) (hn : 2≤n)
    (avoid : Avoid (B+8^n) i x) (hit : Path 1 i x (B+k) (B+z)) :
    Avoid (8^n) k z := by
  have d : 64 ∣ B := Nat.dvd_trans (Nat.pow_dvd_pow 8 hn) div
  intro C a b t v time p
  have q := lifted div hn avoid hit p (by omega)
  have := avoid _ (Nat.dvd_add d a) (by omega) _ _ (by omega) q
  omega

theorem portion {a : Nat} (hn : 2≤n) (ha : a≤7) (eq : B=a*8^n)
    (entry : B<i → x≤B+H) (room : 7*n≤H)
    (avoid : Avoid (B+8^n) i x) (p : Path 1 i x j y)
    (stop : j≤B+8^n) (high : B≤y) :
    ∃ k z, z≤H ∧ Path 1 i x (B+k) (B+z) ∧ Path 1 k z (j-B) (y-B) := by
  have div : 8^n ∣ B := by rw [eq];exact Nat.dvd_mul_left _ _
  have d : 64 ∣ 8^n := Nat.pow_dvd_pow 8 hn
  have bd := Nat.dvd_trans d div
  have pos : 0<8^n := O.pow_pos _
  induction j generalizing y with
  | zero =>
    have := avoid B bd (by omega) _ _ (by omega) p
    omega
  | succ j ih =>
    have early : B≤j := by
      by_cases bad : j<B
      · have := avoid B bd (by omega) _ _ (by omega) p;omega
      omega
    have start : Path 1 i x (B+(j+1-B)) (B+(y-B)) := by
      rw [Nat.add_sub_of_le (by omega : B≤j+1),Nat.add_sub_of_le high];exact p
    by_cases same : i=j+1
    · have := (fromPath p).same same.symm
      have := entry (by omega)
      exact ⟨_,_,by omega,start,.refl _ _⟩
    have := p.order
    obtain ⟨v,_,last,path⟩ := p.read
    obtain ⟨prev,step⟩ := path j (by omega) (by omega)
    rw [last] at step
    have clock := Speed.prefixDigits div (by omega : j-B<8^n)
    rw [Nat.add_sub_of_le early] at clock
    by_cases prior : B≤v j
    · obtain ⟨k,z,hz,hit,q⟩ := ih prev (by omega) prior
      have cap := avoid _ (Nat.dvd_add bd d) (Nat.le_refl _) _ _ (by omega) prev
      have h := Speed.prefixDigits div (by omega : v j-B<8^n)
      rw [Nat.add_sub_of_le prior] at h
      rw [show j+1-B=j-B+1 by omega]
      refine ⟨k,z,hz,hit,q.trans (.step ?_ (.refl _ _))⟩
      omega
    have smaller : v j/8^n<a := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
    have digit : O.s (v j)=O.s (v j/8^n)+O.s (v j%8^n) := O.splitDigit _ _
    rw [O.small (v j/8^n) (by change _<8;omega)] at digit
    have bc : O.s B=a := by rw [eq,Early.pref,O.small a (by change a<8;omega)]
    have cost : O.s (v j%8^n)≤7*n := O.lowDigits _ _ (Nat.mod_lt _ pos)
    exact ⟨_,_,by omega,start,.refl _ _⟩

theorem offset {a : Nat} (hn : 2≤n) (ha : a≤7) (eq : B=a*8^n)
    (entry : B<i → x≤B+H) (room : 7*n≤H) (old : Slow n H)
    (tag : Tagged 1 1 0 i x) (avoid : Avoid (B+8^n) i x)
    (p : Path 1 i x (B+8^n) y) : 2*y≤2*B+8^n := by
  by_cases high : B≤y
  · obtain ⟨k,z,hz,hit,q⟩ := portion hn ha eq entry room avoid p (Nat.le_refl _) high
    have ph := (fromPath hit).tagged tag
    have lab : Tagged 1 1 0 k z := by
      unfold Tagged at ph ⊢
      rw [show phase 1 0 k z=phase 1 0 (B+k) (B+z) by unfold phase;omega]
      exact ph
    have d : 8^n ∣ B := by rw [eq];exact Nat.dvd_mul_left _ _
    rw [Nat.add_sub_cancel_left] at q
    have := old k z _ hz lab q (inheritAvoid d hn avoid hit)
    omega
  have : 0<8^n := O.pow_pos _
  omega

end Classification.Octal.Third
