import Classification.OctalAfterR
import Classification.OctalFourth

namespace Classification.Octal.GateBound
open Clock Envelope Ascend

/-- Split at the first eighth of the coefficient-four word. -/
def SplitAtQ (h u : Nat) :=
  ∀ r w, Run O h 4 u (8^(h-1)) r w →
    w≤((5*8^(h-3)+8^(h-17):Nat):Int) ∨ ((8^(h-2):Nat):Int)≤w+14*(h:Int)

def JumpEarly (h : Nat) :=
  ∀ x, x<8^h → 8^(h-2)≤x+14*h → Tagged 1 3 0 0 x →
    ∃ j y, j≤2*8^(h-1) ∧ 8^h≤y ∧ Path 3 0 x j y

def ThirdDelay (h : Nat) :=
  HoldOff 1 3 (5*8^(h-3)+8^(h-17)) (8^h) (late h 2)

variable {h u i j x y r M : Nat} {w : Int}

/-- Remove a clock prefix of weight one without weakening the step equality. -/
theorem shiftExact {m c : Nat} (lo : 8^m≤i) (hi : j≤8*8^m)
    (p : Path (c+1) i x j y) : Path c (i-8^m) x (j-8^m) y := by
  induction p with
  | refl => exact .refl _ _
  | @step t v z k b eq tail ih =>
    have := tail.order
    have d := sevenClock (m:=m) (t:=t-8^m) (by omega)
    rw [Nat.add_sub_of_le lo,show O.s (8^m)=1 from O.powSum m] at d
    have after := ih (by omega) hi
    rw [show t+1-8^m=t-8^m+1 by omega] at after
    exact .step (by omega) after

/-- A large input at Q forces a repeat before the forbidden window. -/
theorem largeAtQ (hh : 74≤h) (s : Scene h 1 3 u) (early : JumpEarly h)
    (p : Run O h 4 u (8^(h-1)) r w) (high : ((8^(h-2):Nat):Int)≤w+14*(h:Int)) :
    ∃ k, 8^(h-1)≤k ∧ k<3*8^(h-1) ∧ RepeatAt h 4 u k := by
  let Q := 8^(h-1)
  have big : 300*(h-2)+600<8^(h-2) := Reverse.growth O _ (by omega)
  have pos : 0≤w := by omega
  have run : Run O h 4 u Q r w.toNat := by rw [Int.toNat_of_nonneg pos];exact p
  have small : w<((8^h:Nat):Int) := runHigh O (fits O s.setup) p
  have tag := runTag s p pos
  have lab : Tagged 1 3 0 0 w.toNat := by
    have g : Envelope.phase 4 0 Q w.toNat=Envelope.phase 3 0 0 w.toNat := by
      have : Q%7=1 := power _
      unfold Envelope.phase;omega
    unfold Tagged
    rw [← g];exact tag
  obtain ⟨j,y,lim,top,path⟩ := early _ (by omega) (by omega) lab
  have e : 3+O.s Q=4+O.s 0 := by rw [show O.s Q=1 from O.powSum _,O.s_zero]
  obtain ⟨k,z,time,hit,t⟩ := Speed.translate e (fun _ lt => sevenClock (m:=h-1) (by omega))
    (by intro _ _;simp only [Nat.zero_add,O.s_zero]) path lim top
  rw [Nat.zero_add] at t hit
  have pow : 8^h=8*Q := by unfold Q;rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  change k≤Q+2*Q at time
  obtain ⟨l,b,left,bigOutput,q,rep⟩ := GateBound.truncate s run t (by omega) hit
  have order := q.order
  have step : Q≤l := by
    by_cases short : Q=l+1
    · have same : b=w.toNat := (fromPath q).same short.symm
      omega
    omega
  exact ⟨l,step,by change l<3*Q;omega,rep⟩

private theorem extendExact {k v : Nat} (path : Path 4 k v j w.toNat)
    (pos : 0≤w) (out : 0≤trial O h 4 j w) :
    Path 4 k v (j+1) (trial O h 4 j w).toNat := by
  apply path.trans
  refine .step ?_ (.refl _ _)
  rw [trial,if_pos pos] at out ⊢
  omega

/-- Starting from a small state at Q, every subsequent nonnegative
    portion begins either there, at a reset, or at a sign change. -/
theorem smallAtQ (s : Scene h 1 3 u) (wide : 7*h+5≤M)
    (small : ∀ r v, Run O h 4 u (8^(h-1)) r v → v≤(M:Int))
    (p : Run O h 4 u j r w) (lo : 8^(h-1)≤j) (pos : 0≤w) :
    ∃ k x, 8^(h-1)≤k ∧ x≤M ∧ Tagged 1 4 0 k x ∧ Path 4 k x j w.toNat := by
  induction p with
  | init => have : 0<8^(h-1) := O.pow_pos _;omega
  | @advance t n v prev ok lt ih =>
    have next : Run O h 4 u (t+1) n (trial O h 4 t v) := .advance prev ok lt
    by_cases eq : 8^(h-1)=t+1
    · have b := small n _ (eq.symm ▸ next)
      exact ⟨t+1,_,lo,by omega,runTag s next pos,.refl _ _⟩
    by_cases nonneg : 0≤v
    · obtain ⟨k,x,l,b,g,q⟩ := ih (by omega) nonneg
      exact ⟨k,x,l,b,g,extendExact q nonneg pos⟩
    refine ⟨t+1,_,lo,?_,runTag s next pos,.refl _ _⟩
    rw [trial,if_neg nonneg,show O.D=7 from rfl];omega
  | @repeatRow t n v prev ok big ih =>
    have next : Run O h 4 u t (n+1) (trial O h 4 t v-(8^h:Nat)) := .repeatRow prev ok big
    have b := (repeatSmall O (fits O s.setup) ok big).2.2.1
    change trial O h 4 t v-((8^h:Nat):Int)<((7*h+4:Nat):Int) at b
    exact ⟨t,_,lo,by omega,runTag s next pos,.refl _ _⟩

theorem splitQuiet (hh : 74≤h) (s : Scene h 1 3 u) (split : SplitAtQ h u)
    (early : JumpEarly h) (hold : ThirdDelay h) :
    ∀ i, 3*8^(h-1)≤i → i<late h 3 → ¬RepeatAt h 4 u i := by
  intro i lo hi hit
  let Q := 8^(h-1)
  let M := 5*8^(h-3)+8^(h-17)
  have wide : 7*h+5≤M := by
    have : 300*(h-3)+600<8^(h-3) := Reverse.growth O _ (by omega)
    have : 0<8^(h-17) := O.pow_pos _
    unfold M;omega
  have qpos : 0<Q := O.pow_pos _
  have cutoff (d : Nat) : late h d=d*Q+8^(h-8) := by
    rw [late,Nat.succ_mul,Nat.mul_assoc,← Nat.pow_add,show 7+(h-8)=h-1 by omega]
  have pow : 8^h=8*Q := by unfold Q;rw [← Nat.pow_succ',show (h-1).succ=h by omega]
  change 3*Q≤i at lo
  have small : 8^(h-8)≤Q := O.pow_mono (by omega : h-8≤h-1)
  rw [cutoff] at hi
  have time : i<8^h := by omega
  obtain ⟨r,w,p,top⟩ := hit
  have all : ∃ k x y, Q≤k ∧ x≤M ∧ 8^h≤y ∧ Tagged 1 4 0 k x ∧ Path 4 k x (i+1) y := by
    by_cases large : ∃ n v, Run O h 4 u Q n v ∧ ((8^(h-2):Nat):Int)≤v+14*(h:Int)
    · obtain ⟨n,v,q,g⟩ := large
      obtain ⟨j,l,b,rep⟩ := largeAtQ hh s early q g
      change j<3*Q at b
      obtain ⟨k,x,y,L,B,H,t,path⟩ := portion s rep (by omega : j<i) time p top
      exact ⟨k,x,y,Nat.le_trans l L,by omega,H,t,path⟩
    have init : ∀ n v, Run O h 4 u Q n v → v≤(M:Int) :=
      fun n v q => (split n v q).resolve_right (fun b => large ⟨n,v,q,b⟩)
    have ok := (safe O s.setup.large (fits O s.setup) s.setup.init p time).1
    have pos := (repeatSmall O (fits O s.setup) ok top).1
    obtain ⟨k,x,l,b,t,path⟩ := smallAtQ s wide init p (by omega) pos
    exact ⟨k,x,_,l,b,by omega,t,extendExact (h:=h) path pos (by omega)⟩
  obtain ⟨k,x,y,l,b,g,t,path⟩ := all
  have tag := (shiftOne (m:=h-1) l (by change i+1≤8*Q;omega) t (fromPath path)).1
  have translated := shiftExact (m:=h-1) l (by change i+1≤8*Q;omega) path
  have := hold b tag translated (by rw [cutoff];change i+1-Q≤_;omega)
  omega

end Classification.Octal.GateBound
