import Classification.Decimal.Lag.Defs

namespace Classification.Decimal.Lag
open Envelope
set_option Elab.async false

/-- At each input clock allow a new start at height at most 240,
    then impose the strict lag before applying the scalar bound. -/
private def scan : Nat → Nat → Nat → Nat → Bool
  | 0,_,_,v => decide (v≤240)
  | n+1,i,q,v =>
    decide (v<20000) &&
      scan n (i+1) (2*q%9) (boundStep 2 0 i q (min (i-2) (max 240 v)))

section
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private theorem scan1 : scan 10000 0 1 240=true := by decide +kernel

private theorem scan2 : scan 10000 0 2 240=true := by decide +kernel

private theorem scan4 : scan 10000 0 4 240=true := by decide +kernel

private theorem scan5 : scan 10000 0 5 240=true := by decide +kernel

private theorem scan7 : scan 10000 0 7 240=true := by decide +kernel

private theorem scan8 : scan 10000 0 8 240=true := by decide +kernel
end

attribute [local irreducible] scan

private theorem suffix {q i : Nat} (tag : q%3≠0) (lim : q<9) (time : i≤10000) :
    ∃ b, scan (10000-i) i q b=true := by
  induction i generalizing q with
  | zero =>
    refine ⟨240,?_⟩
    rcases (show q=1 ∨ q=2 ∨ q=4 ∨ q=5 ∨ q=7 ∨ q=8 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl
    · exact scan1
    · exact scan2
    · exact scan4
    · exact scan5
    · exact scan7
    exact scan8
  | succ i ih =>
    let prev := 5*q%9
    have e : 2*prev%9=q := by unfold prev;omega
    obtain ⟨b,g⟩ := ih (q:=prev) (by unfold prev;omega) (by unfold prev;omega) (by omega)
    rw [show 10000-i=10000-(i+1)+1 by omega,scan,Bool.and_eq_true,e] at g
    exact ⟨_,g.2⟩

private theorem follow {i x j y : Nat} (time : j≤10000) (low : x≤240)
    (p : Trail i x j y) :
    ∃ b, scan (10000-j) j (phase 2 0 j y) b=true ∧ y≤max 240 b := by
  induction p with
  | start tag =>
    obtain ⟨b,g⟩ := suffix tag (Nat.mod_lt _ (by decide)) time
    exact ⟨b,g,by omega⟩
  | @step k v w _ lag le update ih =>
    obtain ⟨b,g,h⟩ := ih (by omega)
    rw [show 10000-k=10000-(k+1)+1 by omega,scan,Bool.and_eq_true] at g
    have top := boundStepSpec (H:=0) (v:=min (k-2) (max 240 b))
      (by omega) (by omega : v≤max 0 (min (k-2) (max 240 b)))
      (by omega : k<10000) (q:=phase 2 0 k v) rfl (y:=w) le
    rw [update]
    exact ⟨_,g.2,Nat.le_trans top (Nat.le_max_right _ _)⟩

theorem short {i x y : Nat} (low : x≤240) (p : Trail i x 10000 y) : y≤240 := by
  obtain ⟨b,g,top⟩ := follow (Nat.le_refl _) low p
  rw [Nat.sub_self,scan,decide_eq_true_eq] at g
  omega

end Classification.Decimal.Lag
