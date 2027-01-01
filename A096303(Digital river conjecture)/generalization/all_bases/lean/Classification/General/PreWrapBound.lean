import Classification.General.PreWrapRate

/-! Exclude a target at any leading spatial digit from a fixed clock interval. The endpoint may occur before the last clock cut. -/
namespace Classification.General.PreFast.Sync.Grid
open Mass Matched LinePortion LinePrice DigitBand PreDelay
variable {b k j u v d i w a h g K q t l x y : Nat} {allow : Int → Prop} {A p : Int} {z : Weight}

def Barrier (b k g q u v x y : Nat) (allow : Int → Prop) :=
  ∀ {l t : Nat} {f : Nat → Nat} {p : Int}, u*b^k≤l → l≤t → t≤v*b^k →
    f l≤x*b^(k+1) → ExactPortion b (g+q:Nat) l t f → allow p →
    PortionPhase b (g+q:Nat) l t f p → f t<y*b^(k+1)

theorem remove (hb : 128≤b) (time : v≤b) (init : x<y) (fit : y≤b)
    (ban : PreObserve.Exclusion b ((g:Int)+q-↑(b-y:Nat)) allow u v (b-y+x) k) :
    Barrier b k g q u v x y allow := by
  intro l t f p low ord high start seg ok ph
  let W := (b-y)*b^(k+1)
  have base : 2≤b := by omega
  have width : W+y*b^(k+1)=b^(k+2) := by
    unfold W
    rw [← Nat.add_mul,Nat.sub_add_cancel fit,← Nat.pow_succ']
  have clock : v*b^k≤b^(k+1) := by rw [Nat.pow_succ'];exact Nat.mul_le_mul_right _ time
  have stop := Nat.pow_le_pow_right (by omega : 0<b) (by omega : k+1≤k+2)
  have pos := Nat.pow_pos (n:=k+1) (by omega : 0<b)
  have := Nat.mul_lt_mul_of_pos_right init pos
  apply Nat.lt_of_not_ge
  intro hit
  obtain ⟨s,left,right,met,before⟩ := WidePrice.crossing (x:=fun j => W+f j)
    ord (by omega : W+f l<b^(k+2)) (by omega : b^(k+2)≤W+f t)
  obtain ⟨run,tag⟩ := WidePrice.add_head (k:=k+1) base
    (seg.restrict (Nat.le_refl _) right) (ph.restrict (Nat.le_refl _) right)
    before (b-y) rfl (by omega)
  rw [Int.ofNat_add] at run tag
  have one : PortionHit b ((g:Int)+q-↑(b-y:Nat)) (b^(k+2)) l s
      (fun j => W+f j) (b^(k+2)-s) (W+f s-b^(k+2)) :=
    ⟨left,run,before,by omega,by omega⟩
  apply ban one ok tag low (by omega)
  rw [Nat.add_mul (b-y)]
  exact Nat.add_le_add_left start _

structure Base (b g : Nat) (allow : Int → Prop) : Prop where
  hb : 128≤b
  top : b≤256
  cap : g≤b
  rot : ∀ k, 8≤k → Rotates (b^k) allow
  peak : ∃ A K, 5*((g:Int)-A)≤3*(b:Int) ∧ LinearPeak b A K allow
  fast : ∀ c, Realizes b c 1 allow → (g:Int)≤c

def Valid (b q u v x y : Nat) (s : Bool) :=
  u<v ∧ v≤b ∧ x<y ∧ y≤b ∧ Test b q (b-y) u v (b-y+x) (wt b s)

theorem Base.bound (r : Base b g allow) {s : Bool} (cal : validStrong b=true)
    (pass : Valid b q u v x y s) :
    ∃ N, ∀ k≥N, Barrier b k g q u v x y allow := by
  obtain ⟨ord,time,initial,last,test⟩ := pass
  obtain ⟨j,depth,calib⟩ := choose r.hb cal s
  obtain ⟨d,M,span,peak⟩ := r.peak
  obtain ⟨N,h⟩ := exclusion r.hb span r.cap peak r.fast r.rot calib depth ord time
    (by omega : b-y+x≤b) test
  exact ⟨N,fun k hk => remove r.hb time initial last (h k hk)⟩

end Classification.General.PreFast.Sync.Grid
