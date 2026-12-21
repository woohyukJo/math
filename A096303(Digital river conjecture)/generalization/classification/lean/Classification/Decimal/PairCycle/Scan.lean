import Classification.Decimal.PairCycle.LagDefs

namespace Classification.Decimal.PairCycle
open Envelope
set_option Elab.async false

/-- Insert fresh starts before imposing the lag condition. Only the
    coefficient-one scan uses the restriction at clocks ending in two. -/
private def cap (c i v : Nat) :=
  if c=1 ∧ i%10=2 then min (i-1) (max 240 v) else max 240 v

/-- The phase for boundStep has zero extra clock cost. -/
private def label (p d i : Nat) :=
  ((if i%2=0 then 9-p else p)+9-d)%9

private def scan (p c d : Nat) : Nat → Nat → Nat → Bool
  | 0,_,v => decide (v≤232)
  | n+1,i,v => decide (v≤1322) && scan p c d n (i+1)
      (boundStep c 0 i (label p d i) (cap c i v)-d)

section
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private theorem first : scan 3 0 0 10000 0 240=true := by decide +kernel
private theorem second : scan 6 0 1 10000 0 240=true := by decide +kernel
private theorem third : scan 3 1 0 10000 0 240=true := by decide +kernel

end

attribute [local irreducible] scan

variable {p c d i j k x y : Nat}

private def Covered (p c d k i x : Nat) :=
  Stamp p c d i x ∧ ∃ v, scan p c d (10000-i) i v=true ∧ x≤max 240 v ∧ (k<i → x≤v)

private theorem seed (test : scan p c d 10000 0 240=true)
    (tag : Stamp p c d i x) (time : i≤10000) (low : x≤240) : Covered p c d i i x := by
  suffices suffix : ∀ k≤10000, ∃ v, scan p c d (10000-k) k v=true by
    obtain ⟨v,g⟩ := suffix i time
    exact ⟨tag,v,g,by omega,by omega⟩
  intro k
  induction k with
  | zero => intro _;exact ⟨240,test⟩
  | succ k ih =>
    intro lim
    obtain ⟨v,g⟩ := ih (by omega)
    rw [show 10000-k=10000-(k+1)+1 by omega,scan,Bool.and_eq_true] at g
    exact ⟨_,g.2⟩

private theorem Covered.next (g : Covered p c d k i x) (time : i<10000) (cost : d≤1)
    (lag : c=1 → i%10=2 → x<i) (le : y+D.s i+d≤x+D.s x+c)
    (update : phase c d (i+1) y=2*phase c d i x%9) : Covered p c d k (i+1) y := by
  obtain ⟨tag,v,check,low,_⟩ := g
  rw [show 10000-i=10000-(i+1)+1 by omega,scan,Bool.and_eq_true,decide_eq_true_eq] at check
  have eq : phase c 0 i x=label p d i := by
    unfold label
    rw [← tag.2]
    unfold phase;omega
  have room : x≤cap c i v ∧ cap c i v≤1322 := by
    unfold cap
    split
    next h => have := lag h.1 h.2;omega
    omega
  have top := boundStepSpec (H:=0) (v:=cap c i v) (by omega) (by omega) time eq
    (by omega : y+d+D.s i≤x+D.s x+c)
  have raw : y≤boundStep c 0 i (label p d i) (cap c i v)-d := by omega
  exact ⟨tag.step update,_,check.2,Nat.le_trans raw (Nat.le_max_right _ _),fun _ => raw⟩

private theorem Covered.bound (g : Covered p c d i j y) (time : j≤10000) :
    y≤1322 ∧ (j=10000 → i<j → y≤232) := by
  obtain ⟨_,v,check,low,last⟩ := g
  by_cases e : j=10000
  · rw [show 10000-j=0 by omega,scan,decide_eq_true_eq] at check
    exact ⟨by omega,fun _ a => Nat.le_trans (last a) check⟩
  rw [show 10000-j=10000-(j+1)+1 by omega,scan,Bool.and_eq_true,decide_eq_true_eq] at check
  exact ⟨by omega,by omega⟩

private theorem basic (test : scan p 0 d 10000 0 240=true) (cost : d≤1)
    (time : j≤10000) (low : x≤240) (tag : Stamp p 0 d i x) (path : Track 0 d i x j y) :
    Covered p 0 d i j y := by
  induction path with
  | start => exact seed test tag time low
  | step _ le eq ih => exact (ih (by omega)).next time cost (by intro;omega) le eq

theorem weak {p d : Nat} (h : Weak p d) : PairCycle.Bound p 0 d 10000 240 1330 240 := by
  obtain ⟨k,e,hk,test⟩ : ∃ k e, d=k+e ∧ k≤1 ∧ scan p 0 k 10000 0 240=true := by
    rcases h with rfl|⟨rfl,hd⟩
    · exact ⟨0,d,by omega,by decide,first⟩
    exact ⟨1,d-1,by omega,by decide,second⟩
  obtain ⟨small,check⟩ := test
  subst d
  intro i j x y time low tag path
  by_cases tiny : y<e%9
  · omega
  have order := path.time
  by_cases same : j=i
  · rw [path.same same];omega
  obtain ⟨le,q⟩ := shiftPath (by decide : 0≤1) path (by omega)
  have st : Stamp p 0 k i (x-e%9) := by
    refine ⟨tag.1,?_⟩
    rw [← shiftPhase le]
    exact tag.2
  have b := (basic check small time (by omega) st q).bound time
  exact ⟨by omega,fun last => by have := b.2 last (by omega);omega⟩

theorem lagShort {i x y : Nat} (hx : x≤240) (p : Lag i x 10000 y) : y≤240 := by
  suffices follow : ∀ j z, j≤10000 → Lag i x j z → Covered 3 1 0 i j z by
    have g := follow 10000 y (Nat.le_refl _) p
    obtain ⟨_,v,check,low,_⟩ := g
    rw [Nat.sub_self,scan,decide_eq_true_eq] at check
    omega
  intro j z time path
  induction path with
  | start tag => exact seed third tag time hx
  | step _ lag le eq ih =>
    exact (ih (by omega)).next time (by decide) (fun _ => lag) le eq

end Classification.Decimal.PairCycle
