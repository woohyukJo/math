import Classification.Seven.Floors
import Classification.Seven.Scan

namespace Classification.Seven

variable {i j x y r n H V u : Nat}

theorem longFloor (hr : 2≤r) (hn : 2*height r+1≤n) (d : Nat) :
    Bound 0 d (7^n) (7^r) (2*7^(height r)) (7^r) :=
  extendPower (by omega) hn (fun t => floors (by decide : 0≤1) weak r hr (d+t))

theorem late (hr : 2≤r) (hn : 2*height r+1≤n) {m : Nat} (hm : n<m)
    (lo : 7^n≤i) (hi : j≤7^m) (small : x≤7^r) (tag : Tagged 1 0 i x)
    (p : Track 1 0 i x j y) : y≤2*7^(height r) ∧ (j=7^m → y≤7^r) := by
  have sz : 7≤7^(m-n) := R.pow_mono (by omega : 1≤m-n)
  have g := suffix (c:=1) (d:=0) (B:=0) (q:=1) (n:=n) (m:=m)
    (by omega) (by omega) (by omega) (by intro;omega) (by
      intro v hv _
      have := R.s_pos v hv
      rw [R.s_zero];omega) (longFloor hr hn)
  rw [Nat.one_mul] at g
  have := p.time
  have h := g lo (by omega) (by omega) tag p
  exact ⟨by omega,fun e => by have := h.2 (by omega);omega⟩

def Delay := ∀ {r i j x y : Nat}, 7≤r → x≤7^(r-3)-1 → j≤50*7^(r-3) →
  Tagged 1 0 i x → Track 1 0 i x j y → y<7^r

theorem charge {t : Nat} (lo : 50≤t) (hi : t<343) : 2≤R.s t := by
  have e : R.s t=R.s (t/49)+R.s (t%49) := R.splitDigit t 2
  rw [R.small (t/49) (by change t/49<7;omega)] at e
  by_cases h : 2≤t/49
  · omega
  have := R.s_pos (t%49) (by omega)
  omega

private theorem fromFloor (law : Delay) (hr : 7≤r)
    (floor : ∀ b, Bound 0 b (7^(r-3)) H V H) (low : 6*r≤H)
    (fit : V≤2*7^u) (hu : 1≤u) (digits : 2*u+1≤r)
    (gap : V+687≤7^r) :
    Bound 1 0 (7^r) (7^(r-3)-1) (2*7^r-687) (7^r+6*r) := by
  have big : 300*r+600<7^r := Reverse.growth R _ (by omega)
  have powerBound : 7^(r-3)≤7^r := R.pow_mono (Nat.sub_le _ _)
  have tail := suffix (B:=7^r) (q:=50) (c:=1) (d:=0) (n:=r-3) (m:=r)
    (by omega) (by omega) (by rw [show r-(r-3)=3 by omega];decide)
    (by intro v hv;have : R.s v≤6*r := R.lowDigits _ _ hv;omega)
    (by
      intro t lo hi
      rw [show r-(r-3)=3 by omega] at hi
      have := charge lo hi
      rw [show R.s (7^r)=1 from R.powSum _];omega) floor
  have high : ∀ ⦃i j x y⦄, j≤7^r → x≤7^(r-3)-1 → Tagged 1 0 i x →
      Track 1 0 i x j y → y≤7^r+V := by
    intro i j x y time small tag p
    exact peak (by omega) time tag p (fun _ _ q b => Nat.le_of_lt (law hr small b tag q)) tail
  intro i j x y time small tag p
  refine ⟨by have := high time small tag p;omega,?_⟩
  intro endAt
  subst j
  apply drain (V:=V) (H:=7^(r-3)-1) (by omega) high _ small tag p
  intro t v z lt last bound large step
  by_cases below : v<7^r
  · have : R.s v≤6*r := R.lowDigits _ _ below
    omega
  have sub := R.subadd (7^r) (v-7^r)
  rw [Nat.add_sub_of_le (by omega : 7^r≤v),show R.s (7^r)=1 from R.powSum _] at sub
  have top := twoDigits hu (by omega : v-7^r≤2*7^u)
  have bottom := twoDigits hu (by omega : 7^r-1-t≤2*7^u)
  have cost : R.s (7^r-1-t)+R.s t=6*r := R.complement _ _ lt
  omega

theorem word (law : Delay) (hr : 7≤r) :
    Bound 1 0 (7^r) (7^(r-3)-1) (2*7^r-687) (7^r+6*r) := by
  have big : 300*r+600<7^r := Reverse.growth R _ (by omega)
  intro i j x y time low tag p
  by_cases small : r≤20
  · have b (d : Nat) : Bound 0 d (7^(r-3)) 120 411 120 :=
      extendPower (n:=4) (by decide) (by omega) (fun _ => weak _)
    exact fromFloor law hr b (by omega) (by decide : 411≤2*7^3) (by decide) (by omega) (by omega) time low tag p
  let m := r/5
  have f := heightFit m
  have len : 2*height m+1≤r-3 := by
    by_cases a : r≤29
    · have : height m≤7 := by unfold height m;repeat' first | omega | split
      omega
    have : 2*height m+1+3≤r := by unfold m at *;omega
    omega
  have base : 6*r≤7^m := by
    by_cases a : m=4
    · have : r≤24 := by unfold m at *;omega
      rw [a];omega
    have : 300*m+600<7^m := Reverse.growth R _ (by unfold m;omega)
    unfold m at *;omega
  have u : 4*7^(height m)≤7^r := by
    have t : 7^(height m+1)≤7^r := R.pow_mono (by omega : height m+1≤r)
    rw [Nat.pow_succ] at t;omega
  exact fromFloor law hr (longFloor (by unfold m;omega : 2≤m) len) base
    (Nat.le_refl _) (by omega) (by omega) (by omega) time low tag p

end Classification.Seven
