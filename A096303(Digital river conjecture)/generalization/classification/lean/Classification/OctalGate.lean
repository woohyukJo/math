import Classification.OctalFirstRepeat
namespace Classification.Octal.GateBound
open Clock Envelope

variable {h a u i j x y r n v : Nat} {w : Int}

/-- The auxiliary clock continues only through the first tentative
    output at least P. No repeat is included in this relation. -/
inductive UntilRepeat (h c : Nat) : Nat → Int → Prop
  | hit {i w} (time : i<8^h) (high : (8^h:Nat)≤trial O h c i w) : UntilRepeat h c i w
  | more {i w} (time : i<8^h) (small : trial O h c i w<((8^h:Nat):Int))
      (later : UntilRepeat h c (i+1) (trial O h c i w)) : UntilRepeat h c i w

/-- The uninterrupted positive part began below the delay allowance. -/
def Modest (h a i : Nat) (w : Int) :=
  0≤w → ∃ k x, x≤8^(h/2) ∧ Tagged a (a+1) 0 k x ∧ Track (a+1) 0 k x i w.toNat

theorem extendModest (s : Scene h a 1 u)
    (path : Run O h (a+1) u i r w) (time : i<8^h)
    (small : trial O h (a+1) i w<((8^h:Nat):Int))
    (old : Modest h a i w) :
    Modest h a (i+1) (trial O h (a+1) i w) := by
  let z := trial O h (a+1) i w
  intro good
  change 0≤z at good
  by_cases pos : 0≤w
  · obtain ⟨k,x,hx,t,p⟩ := old pos
    have eq : z=w+O.s w.toNat+(a+1:Nat)-O.s i := by unfold z;rw [trial,if_pos pos]
    refine ⟨k,x,hx,t,.step p ?_ ?_⟩
    · change z.toNat+O.s i+0≤_;omega
    change Envelope.phase (a+1) 0 (i+1) z.toNat=_
    have := residue w.toNat
    have := residue i
    unfold Envelope.phase;omega
  have ok := (safe O s.setup.large (fits O s.setup) s.setup.init path time).1
  have next : Run O h (a+1) u (i+1) r z := .advance path ok small
  have eq : z=w+(7*h:Nat)+(a+1:Nat)-O.s (-1-w).toNat-O.s (i+1) := by
    unfold z;rw [trial,if_neg pos];rfl
  have := (size h s.height).2.2.2.1
  have := s.cycle
  exact ⟨i+1,z.toNat,by omega,runTag s next good,.start⟩

theorem exitLate (s : Scene h a 1 u) (wait : GateDelay a h)
    (path : Run O h (a+1) u i r w) (old : Modest h a i w) (exit : UntilRepeat h (a+1) i w) :
    ∃ t, late h 1≤t ∧ t<8^h ∧ RepeatAt h (a+1) u t := by
  induction exit with
  | @hit t z lt high =>
    have ok := (safe O s.setup.large (fits O s.setup) s.setup.init path lt).1
    have pos := (repeatSmall O (fits O s.setup) ok high).1
    refine ⟨t,?_,lt,r,z,path,high⟩
    obtain ⟨k,x,hx,tag,p⟩ := old pos
    let b := trial O h (a+1) t z
    have eq : b=z+O.s z.toNat+(a+1:Nat)-O.s t := by unfold b;rw [trial,if_pos pos]
    change ((8^h:Nat):Int)≤b at high
    have q : Track (a+1) 0 k x (t+1) b.toNat := by
      apply Track.step p (by omega)
      have := residue z.toNat
      have := residue t
      unfold Envelope.phase;omega
    by_cases early : t<late h 1
    · have := wait early hx tag q;omega
    omega
  | more lt small _ ih =>
    have ok := (safe O s.setup.large (fits O s.setup) s.setup.init path lt).1
    exact ih (.advance path ok small) (extendModest s path lt small old)

/-- Two lower crossing estimates, separated from the upper estimate. -/
def Burst (a h : Nat) :=
  ∀ x, x<8^h → 7*8^(h-1)≤x+49*h+1 → Tagged a (a+1) 0 0 x →
    ∃ j y, j≤8^(h-2)+1 ∧ 8^h≤y ∧ Ascend.Path (a+1) 0 x j y

def Relaunch (a h : Nat) :=
  ∀ i x, i≤8^(h-2) → x≤7*h+5 → Tagged a (a+1) 0 i x → UntilRepeat h (a+1) i x

theorem earlyRepeat (s : Scene h a 1 u) (burst : Burst a h)
    (left : u≤8^(h-1)+49*h) :
    ∃ k, k≤8^(h-2) ∧ k<8^h ∧ RepeatAt h (a+1) u k := by
  have hh := s.height
  have g : 300*(h-1)+600<8^(h-1) := Reverse.growth O _ (by omega)
  have pow : 8^h=8^(h-1)*8 := by rw [← Nat.pow_succ,show (h-1).succ=h by omega]
  have lim : 8^(h-2)<8^h := O.powStrict (by omega : h-2<h)
  let x := 8^h-1-u
  have p : Run O h (a+1) u 0 0 x := by
    rw [show (x:Int)=((8^h:Nat):Int)-1-u by unfold x;omega]
    exact .init
  have tag := runTag s p (by omega)
  rw [Int.toNat_ofNat] at tag
  obtain ⟨j,y,time,top,path⟩ := burst x (by unfold x;omega) (by unfold x;omega) tag
  obtain ⟨k,z,t,_,_,rep⟩ := truncate s p path (by omega) top
  exact ⟨k,by omega,by omega,rep⟩

def InGate (h u : Nat) := u≤8^(h-1)+49*h ∨ 8^h≤u+8^(h/2)

theorem transfer (s : Scene h a 1 u) (wait : GateDelay a h) (burst : Burst a h)
    (again : Relaunch a h) (arrive : InGate h u) (hit : Passes O h (a+1) u n v) :
    Near h (8^(h/2)) v := by
  rcases arrive with left|right
  · obtain ⟨i,hi,lt,g⟩ := earlyRepeat s burst left
    obtain ⟨r,x,hx,p⟩ := reset s g lt
    have tag := runTag s p (by omega)
    rw [Int.toNat_ofNat] at tag
    have modest : Modest h a i x := by
      intro _
      rw [Int.toNat_ofNat]
      exact ⟨i,x,by have := (size h s.height).2.2.2.1;omega,tag,.start⟩
    obtain ⟨t,lo,big,rep⟩ := exitLate s wait p modest (again i x hi hx tag)
    exact lateRepeat s rep lo big hit
  exact fromRight s wait right hit

end Classification.Octal.GateBound
