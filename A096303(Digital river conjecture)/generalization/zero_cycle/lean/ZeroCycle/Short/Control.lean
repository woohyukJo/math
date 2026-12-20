import ZeroCycle.Short.Scene
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

def shift (h i : Nat) (a y : Int) :=
  if 0≤y then (R.F y.toNat:Int)+R.s (i+1)-(D*h:Nat)-a
  else -1-((R.F (-1-y).toNat:Int)+a-R.s i)

def Rolling (i A V : Nat) (a : Int) (f : Nat → Nat → Prop) :=
  ∀ j, i≤j → (∀ x≤A, f j x) ∧ (∀ x, f j x → x≤V) ∧
    ∀ x, f j x → R.EqD x ((j:Int)+1-a) → f (j+1) ((R.F x:Int)+a-R.s j).toNat

variable {R} {k h H U J : Nat} {f : Nat → Nat → Prop} {g : Nat → Nat}

theorem Scene.step (c : R.Scene k h H U J)
    (hg : ∀ t, D*k+2*D ≤ g t ∧ 2*g t ≤ h ∧
      ∀ x≤g (t+1), R.F x+2*D≤g t+R.s t)
    {a : Int} (ha : 2-(D:Int) ≤ a) (hb : a≤1)
    {i A V : Nat} (hf : R.Rolling i A V a f)
    (floor : D*h+1≤A) (j : Nat) (hj : i≤j) (hu : j+1<b^h)
    (x : Int) (l : f j (-1-x).toNat) (u : x≤(D*h:Nat)+(g (b^h-(j+1)):Int))
    (phase : R.EqD x (a-2-j)) :
    let y := R.shift h j a x
    f (j+1) (-1-y).toNat ∧ y≤(D*h:Nat)+(g (b^h-(j+1+1)):Int) := by
  have big := c.large
  let t := b^h-1-(j+1)
  have e := R.complement h (j+1) hu
  change R.s t + R.s (j+1)=_ at e
  have d := hf j hj
  have d' := hf (j+1) (by omega)
  have q := hg t
  rw [show b^h-(j+1)=t+1 by unfold t;omega] at u
  rw [show b^h-(j+1+1)=t by unfold t;omega]
  dsimp only
  unfold shift
  split
  · have s := c.growth g hg t x.toNat (by omega)
    exact ⟨d'.1 _ (by omega),by omega⟩
  have s := R.lowDigits h j (by omega)
  obtain ⟨n,w⟩ := phase
  have r := d.2.2 _ l ⟨-n,by rw [Int.mul_neg];omega⟩
  rw [show (-1-(-1-((R.F (-1-x).toNat:Int)+a-R.s j))).toNat =
      ((R.F (-1-x).toNat:Int)+a-R.s j).toNat by omega]
  exact ⟨r,by omega⟩

theorem Scene.physical (c : R.Scene k h H U J)
    {p : Nat} {a : Int} (hp : (R.s p:Int)+a=2) {j : Nat} (hj : j+1<b^h)
    {x : Int} (l : -(b^h:Nat)≤x) (u : x<(b^h:Nat)) :
    R.T (R.drift h) (R.row h p (j+1) x) = R.row h p (j+1+1) (R.shift h j a x) := by
  have := c.large
  unfold shift
  split
  · exact R.rowPositive (by omega) hp hj (by omega) u
  exact R.negRow (by omega) hp (by omega) l (by omega)

theorem Scene.rolling (c : R.Scene k h H U J) (i : Nat) {a : Int}
    (ha : a=2-(D:Int) ∨ a=1) (late : a=1 → J≤i) :
    ∃ f, R.Rolling i H U a f := by
  rcases ha with e|e
  · obtain ⟨f,hf⟩ := c.size.forward (D-2)
    have := R.low
    refine ⟨f,fun j _ => ⟨(hf _ (Nat.zero_le j)).1,(hf _ (Nat.zero_le j)).2.1,?_⟩⟩
    intro x hx phase
    by_cases l : (R.F x:Int)+a<R.s j
    · apply (hf _ (Nat.zero_le _)).1;omega
    exact (hf j (by omega)).2.2 _ hx (by intro _;obtain ⟨m,ph⟩ := phase;exact ⟨m,by omega⟩) _ (by omega)
  obtain ⟨f,hf⟩ := c.size.late
  refine ⟨f,?_⟩
  intro j hj
  have h := hf j (by have := late e;omega)
  refine ⟨h.1,h.2.1,?_⟩
  intro x hx phase
  by_cases l : (R.F x:Int)+a<R.s j
  · apply (hf (j+1) (by have := late e;omega)).1;omega
  exact h.2.2 _ hx (by intro _;obtain ⟨m,ph⟩ := phase;exact ⟨m,by omega⟩) _ (by omega)

theorem Scene.control (c : R.Scene k h H U J)
    {p : Nat} {a : Int} (hp : (R.s p:Int)+a=2)
    (ha : a=2-(D:Int) ∨ a=1) (i : Nat) (hi : i<b^h) (late : a=1 → J≤i)
    (y : Int) (hl : -1-(D*h:Nat)≤y) (hu : y≤(D*h:Nat)+(D:Int))
    (ph : R.EqD (R.row h p (i+1) y) 1) :
    ∃ w, -1-(U:Int)≤w ∧ 2*w≤2*((D*h:Nat):Int)+h ∧
      R.Reaches (R.drift h) (R.row h p (i+1) y) (R.row h p (b^h) w) := by
  have big := c.large
  have small := c.close
  have floor := c.size.floor
  have le := R.pow_mono (by omega : h-1≤h)
  obtain ⟨f,hf⟩ := c.rolling i ha late
  obtain ⟨g,hg⟩ := c.bound
  have aux (n j : Nat) (hj : i≤j) (e : j+1+n=b^h)
      (x : Int) (l : f j (-1-x).toNat) (u : x≤(D*h:Nat)+(g (b^h-(j+1)):Int))
      (phase : R.EqD (R.row h p (j+1) x) 1) :
      ∃ w, -1-(U:Int)≤w ∧ 2*w≤2*((D*h:Nat):Int)+h ∧
        R.Reaches (R.drift h) (R.row h p (j+1) x) (R.row h p (b^h) w) := by
    have l' := (hf j hj).2.1 _ l
    have u' := hg (b^h-(j+1))
    induction n generalizing j x with
    | zero =>
      exact ⟨x,by omega,by omega,by rw [← e];exact R.reachRefl _ _⟩
    | succ n ih =>
      have align := R.rowPhase phase
      rw [show 1-(R.s p:Int)-(j+1:Nat)=a-2-j by omega] at align
      have s := c.step hg (by omega : 2-(D:Int)≤a) (by omega) hf (by omega) j hj (by omega) x l u align
      have phys := c.physical hp (by omega : j+1<b^h) (by omega : -(b^h:Nat)≤x) (by omega)
      obtain ⟨w,lw,uw,r⟩ := ih (j+1) (by omega) (by omega) _ s.1 s.2
        (R.reachPhase (by omega) ⟨1,phys⟩ phase)
        ((hf _ (by omega)).2.1 _ s.1) (hg _)
      exact ⟨w,lw,uw,R.reachTrans ⟨1,phys⟩ r⟩
  have := hg (b^h-(i+1))
  exact aux (b^h-(i+1)) i (by omega) (by omega) y ((hf _ (Nat.le_refl _)).1 _ (by omega)) (by omega) ph
end ZeroCycle.Short.Radix
