import Classification.Decimal.Gate.Reset
namespace Classification.Decimal.GateBound
open Clock Envelope

variable {h d u i j r x y n v : Nat}

/-- Stop the ordinary comparison at its first high output. This
    supplies both a repeat and the prefix to which delay applies. -/
theorem truncate (s : Scene h d u) (run : Run D h (2+d) u i r x)
    (path : Ascend.Path (2+d) i x j y) (hi : j≤10^h) (top : 10^h≤y) :
    ∃ k z, k<j ∧ 10^h≤z ∧ Ascend.Path (2+d) i x (k+1) z ∧
      RepeatAt h (2+d) u k := by
  induction path with
  | refl i x =>
    have g : (x:Int)<((10^h:Nat):Int) := runHigh D (fits D s.setup) run
    omega
  | @step t b w k z eq rest ih =>
    have lt := rest.order
    have small : t<10^h := by omega
    have rule : trial D h (2+d) t b=(w:Int) := by
      rw [trial,if_pos (by omega),Int.toNat_ofNat];omega
    by_cases hit : 10^h≤w
    · exact ⟨t,w,by omega,hit,.step eq (.refl _ _),r,b,run,by rw [rule];omega⟩
    have ok := (safe D s.setup.large (fits D s.setup) s.setup.init run small).1
    have next : Run D h (2+d) u (t+1) r w := by
      rw [← rule]
      exact .advance run ok (by change _<((10^h:Nat):Int);rw [rule];omega)
    obtain ⟨m,v,lim,big,p,rep⟩ := ih next hi top
    exact ⟨m,v,lim,big,.step eq p,rep⟩

theorem fromEarly (s : Scene h 1 u) (run : Run D h 3 u i r x) (clock : i≤2) :
    ∃ k z, k<10^h ∧ 10^h≤z ∧ Track 3 0 i x (k+1) z ∧ RepeatAt h 3 u k := by
  have base : 2≤3 ∧ 3≤5 := by decide
  have ph : Ascend.allowed 3 i x=true := by
    have g := runTag s run (by omega)
    rw [Int.toNat_ofNat] at g
    unfold Tagged Envelope.phase at g
    unfold Ascend.allowed
    rw [decide_eq_true_eq];omega
  have hh := s.height
  have div : 100 ∣ 10^h := Nat.pow_dvd_pow 10 (by omega : 2≤h)
  obtain ⟨j,y,hi,big,p⟩ := Ascend.alignedLower base div (D.pow_pos _) clock ph
    (fun _ => .inl (by decide))
  obtain ⟨k,z,t,top,q,r⟩ := truncate s run p hi big
  exact ⟨k,z,by omega,top,fromPath q,r⟩

/-- The signed initial value has a nonnegative successor by row two.
    If a right-hand tolerance M is available it also controls the height. -/
theorem start (s : Scene h d u) :
    ∃ i x, i≤2 ∧ (x≤9*h+5 ∨ x+1+u=10^h) ∧ Run D h (2+d) u i 0 x := by
  let w : Int := (10^h:Nat)-1-(u:Int)
  have p : Run D h (2+d) u 0 0 w := .init
  by_cases good : 0≤w
  · refine ⟨0,w.toNat,by decide,.inr (by unfold w at *;omega),?_⟩
    rw [Int.toNat_of_nonneg good];exact p
  have hh := s.height
  have large : 10^2≤10^h := D.pow_mono (by omega : 2≤h)
  have coeff : 2+d≤5 := by have := s.stage;omega
  have cap : u≤10^h+9*h := s.input.1
  have sm : 8*D.s (-1-w).toNat≤9*h :=
    smallDigits D h _ (by omega) (by change _≤2*(9*h);unfold w;omega)
  let z := trial D h (2+d) 0 w
  have eq : z=w+(9*h:Nat)+(2+d:Nat)-D.s (-1-w).toNat-1 := by
    unfold z
    rw [trial,if_neg good,show D.s (0+1)=1 from D.small 1 D.nontriv]
    rfl
  have rz : Run D h (2+d) u 1 0 z :=
    negAdvance D s.setup (by change 0<10^h;omega) p (by omega)
  by_cases pos : 0≤z
  · refine ⟨1,z.toNat,by decide,.inl (by omega),?_⟩
    rw [Int.toNat_of_nonneg pos];exact rz
  have low : -(9*h:Nat)-1≤w := by unfold w;omega
  have b : 8*D.s (-1-z).toNat≤9*h :=
    smallDigits D h _ (by omega) (by change _≤2*(9*h);omega)
  let y := trial D h (2+d) 1 z
  have e : y=z+(9*h:Nat)+(2+d:Nat)-D.s (-1-z).toNat-2 := by
    unfold y
    rw [trial,if_neg pos,show D.s (1+1)=2 from D.small 2 (by decide)]
    rfl
  refine ⟨2,y.toNat,by decide,.inl (by omega),?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0≤y)]
  exact negAdvance D s.setup (by change 1<10^h;omega) rz (by omega)

theorem hasRepeat (s : Scene h 1 u) : ∃ i<10^h, RepeatAt h 3 u i := by
  obtain ⟨i,x,t,_,run⟩ := start s
  obtain ⟨k,_,hi,_,_,rep⟩ := fromEarly s run t
  exact ⟨k,hi,rep⟩

def GateDelay (h : Nat) := Delay 3 0 (10^(h/2)) (10^h) (late h 1)

theorem fromRight (s : Scene h 1 u) (wait : GateDelay h)
    (right : 10^h≤u+10^(h/2)) (hit : Passes D h 3 u n v) :
    Near h (10^(h/2)) v := by
  obtain ⟨i,x,t,hx,run⟩ := start s
  have small : x≤10^(h/2) := by have := (size h s.height).2.2.2.1;omega
  obtain ⟨k,z,hi,top,path,rep⟩ := fromEarly s run t
  have tag := runTag s run (by omega)
  rw [Int.toNat_ofNat] at tag
  apply lateRepeat s rep _ hi hit
  by_cases early : k<late h 1
  · have := wait early small tag path;omega
  omega

variable {w : Int}

/-- The auxiliary clock continues only through the first tentative
    output at least P. No repeat is included in this relation. -/
inductive UntilRepeat (h c : Nat) : Nat → Int → Prop
  | hit {i w} (time : i<10^h) (high : (10^h:Nat)≤trial D h c i w) : UntilRepeat h c i w
  | more {i w} (time : i<10^h) (small : trial D h c i w<((10^h:Nat):Int))
      (later : UntilRepeat h c (i+1) (trial D h c i w)) : UntilRepeat h c i w

/-- The uninterrupted positive part began below the delay allowance. -/
def Modest (h i : Nat) (w : Int) :=
  0≤w → ∃ k x, x≤10^(h/2) ∧ Tagged 3 0 k x ∧ Track 3 0 k x i w.toNat

theorem extendModest (s : Scene h 1 u)
    (path : Run D h 3 u i r w) (time : i<10^h)
    (small : trial D h 3 i w<((10^h:Nat):Int))
    (old : Modest h i w) :
    Modest h (i+1) (trial D h 3 i w) := by
  let z := trial D h 3 i w
  intro good
  change 0≤z at good
  by_cases pos : 0≤w
  · obtain ⟨k,x,hx,t,p⟩ := old pos
    have eq : z=w+D.s w.toNat+(3:Nat)-D.s i := by unfold z;rw [trial,if_pos pos]
    refine ⟨k,x,hx,t,.step p ?_ ?_⟩
    · change z.toNat+D.s i+0≤_;omega
    change Envelope.phase 3 0 (i+1) z.toNat=_
    have := residue w.toNat
    have := residue i
    unfold Envelope.phase;omega
  have ok := (safe D s.setup.large (fits D s.setup) s.setup.init path time).1
  have next : Run D h 3 u (i+1) r z := .advance path ok small
  have eq : z=w+(9*h:Nat)+(3:Nat)-D.s (-1-w).toNat-D.s (i+1) := by
    unfold z;rw [trial,if_neg pos];rfl
  have := (size h s.height).2.2.2.1
  exact ⟨i+1,z.toNat,by omega,runTag s next good,.start⟩

theorem exitLate (s : Scene h 1 u) (wait : GateDelay h)
    (path : Run D h 3 u i r w) (old : Modest h i w) (exit : UntilRepeat h 3 i w) :
    ∃ t, late h 1≤t ∧ t<10^h ∧ RepeatAt h 3 u t := by
  induction exit with
  | @hit t z lt high =>
    have ok := (safe D s.setup.large (fits D s.setup) s.setup.init path lt).1
    have pos := (repeatSmall D (fits D s.setup) ok high).1
    refine ⟨t,?_,lt,r,z,path,high⟩
    obtain ⟨k,x,hx,tag,p⟩ := old pos
    let b := trial D h 3 t z
    have eq : b=z+D.s z.toNat+(3:Nat)-D.s t := by unfold b;rw [trial,if_pos pos]
    change ((10^h:Nat):Int)≤b at high
    have q : Track 3 0 k x (t+1) b.toNat := by
      apply Track.step p (by omega)
      have := residue z.toNat
      have := residue t
      unfold Envelope.phase;omega
    by_cases early : t<late h 1
    · have := wait early hx tag q;omega
    omega
  | more lt small _ ih =>
    have ok := (safe D s.setup.large (fits D s.setup) s.setup.init path lt).1
    exact ih (.advance path ok small) (extendModest s path lt small old)

def Relaunch (h : Nat) :=
  ∀ i x, i≤10^(h-2) → x≤9*h+5 → Tagged 3 0 i x → UntilRepeat h 3 i x

theorem earlyRepeat (s : Scene h 1 u)
    (burst : ∀ x, 9*10^(h-1)≤x+81*h+1 →
      ∃ j y, j≤10^(h-2) ∧ 10^h≤y ∧ Ascend.Path 3 0 x j y)
    (left : u≤10^(h-1)+81*h) :
    ∃ k, k≤10^(h-2) ∧ k<10^h ∧ RepeatAt h 3 u k := by
  have hh := s.height
  have g : 300*(h-1)+600<10^(h-1) := Reverse.growth D _ (by omega)
  have pow : 10^h=10^(h-1)*10 := by rw [← Nat.pow_succ,show (h-1).succ=h by omega]
  have lim : 10^(h-2)<10^h := D.powStrict (by omega : h-2<h)
  let x := 10^h-1-u
  have p : Run D h 3 u 0 0 x := by
    rw [show (x:Int)=((10^h:Nat):Int)-1-u by unfold x;omega]
    exact .init
  obtain ⟨j,y,time,top,path⟩ := burst x (by unfold x;omega)
  obtain ⟨k,z,t,_,_,rep⟩ := truncate s p path (by omega) top
  exact ⟨k,by omega,by omega,rep⟩

def InGate (h u : Nat) := u≤10^(h-1)+81*h ∨ 10^h≤u+10^(h/2)

theorem transfer (s : Scene h 1 u)
    (burst : ∀ x, 9*10^(h-1)≤x+81*h+1 →
      ∃ j y, j≤10^(h-2) ∧ 10^h≤y ∧ Ascend.Path 3 0 x j y)
    (again : Relaunch h) (arrive : InGate h u) (hit : Passes D h 3 u n v) :
    Near h (10^(h/2)) v := by
  have hh := s.height
  have wait : GateDelay h := by
    intro i j x y time low tag path
    have cutoff : late h 1≤101*10^(h-3) := by
      unfold late
      rw [show h-3=5+(h-8) by omega,Nat.pow_add,← Nat.mul_assoc 101]
      exact Nat.mul_le_mul_right _ (by decide)
    have le : 10^(h/2)≤10^(h-3) := D.pow_mono (by omega : h/2≤h-3)
    exact Cell.delay Cell.certified (by omega : 8≤h) (by decide : 2≤3 ∧ 3≤4)
      (Nat.le_trans time cutoff) (Nat.le_trans low le) tag path
  rcases arrive with left|right
  · obtain ⟨i,hi,lt,g⟩ := earlyRepeat s burst left
    obtain ⟨r,x,hx,p⟩ := reset s g lt
    have tag := runTag s p (by omega)
    rw [Int.toNat_ofNat] at tag
    have modest : Modest h i x := by
      intro _
      rw [Int.toNat_ofNat]
      exact ⟨i,x,by have := (size h s.height).2.2.2.1;omega,tag,.start⟩
    obtain ⟨t,lo,big,rep⟩ := exitLate s wait p modest (again i x hi hx tag)
    exact lateRepeat s rep lo big hit
  exact fromRight s wait right hit

end Classification.Decimal.GateBound
