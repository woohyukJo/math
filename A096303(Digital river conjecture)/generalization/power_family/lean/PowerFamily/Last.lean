import PowerFamily.Physical
namespace PowerFamily.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

variable {R} {k h H U J : Nat}

theorem Scene.last (c : R.Scene k h H U J) {y : Int} (hy : R.Band h U y) :
    ∃ z : Int, R.Trace (D*h) 1 (b^h-1)
      (fun t => R.run (D*h) 1 t (b^h-1-t) z) ∧
      ∀ t≤b^h-1, R.Within (D*h) (R.run (D*h) 1 t (b^h-1-t) z) ∧
      R.Reaches (R.drift h) (R.row h (b+1) 0 y)
        (R.row h (b+1) (b^h-t) (R.run (D*h) 1 t (b^h-1-t) z)) := by
  have big := c.large
  obtain ⟨z,lo,up,init⟩ := c.lastEntry hy
  let x := fun t => R.run (D*h) 1 t (b^h-1-t) z
  have tr : R.Trace (D*h) 1 (b^h-1) x := by
    intro i hi
    unfold x
    rw [show b^h-1-i=1+(b^h-1-(i+1)) by omega,R.runSplit,run,run,Nat.add_zero]
  obtain ⟨A,V,fw,af,av,_,vw,vs⟩ := c.size.window
  obtain ⟨f,hf⟩ := fw 0
  have roll : R.Rolling 0 A V 0 f := by
    intro i hi
    have r := hf i hi
    refine ⟨r.1,r.2.1,?_⟩
    intro u hu
    by_cases l : R.F u<R.s i
    · apply (hf (i+1) (by omega)).1;omega
    exact r.2.2 _ hu (by intro;contradiction) _ (by omega)
  obtain ⟨g,hg⟩ := c.bound
  let start := R.row h (b+1) 0 y
  have aux (n t : Nat) (e : n+1+t=b^h) :
      f n (-1-x t).toNat ∧ x t≤(D*h:Nat)+(g t:Int) ∧
      R.Reaches (R.drift h) start (R.row h (b+1) (n+1) (x t)) := by
    induction n generalizing t with
    | zero =>
      have hz : x t=z := by unfold x;rw [show b^h-1-t=0 by omega,run]
      rw [hz]
      exact ⟨(hf 0 (by omega)).1 _ (by omega),by omega,1,init⟩
    | succ n ih =>
      obtain ⟨a,u,r⟩ := ih (t+1) (by omega)
      have t1 := (hf n (by omega)).2.1 _ a
      have t2 := hg (t+1)
      have eq := c.finalShift n t (by omega) (x (t+1))
      rw [← tr t (by omega)] at eq
      have bnd := c.step hg (by omega : 2-(D:Int)≤0) (by omega) roll
        (by omega) n (by omega) (by omega) (x (t+1)) a (by rw [show b^h-(n+1)=t+1 by omega];exact u)
      dsimp only at bnd
      rw [eq,show b^h-(n+1+1)=t by omega] at bnd
      have phys := c.physical R.finalPrefix (by omega : n+1<b^h)
        (by omega : -(b^h:Nat)≤x (t+1)) (by omega)
      rw [eq] at phys
      exact ⟨bnd.1,bnd.2,R.reachTrans r ⟨1,phys⟩⟩
  refine ⟨z,tr,?_⟩
  intro t ht
  obtain ⟨m,p,r⟩ := aux (b^h-1-t) t (by omega)
  have l := (hf _ (Nat.zero_le _)).2.1 _ m
  have := hg t
  rw [show b^h-1-t+1=b^h-t by omega] at r
  change R.Within (D*h) (x t) ∧ _
  exact ⟨by unfold Within;omega,r⟩

theorem Scene.common (c : R.Scene k h H U J)
    (hc : R.Collapse (D*h) 1) :
    ∃ Z<b^(2*h+2), ∀ x≤D*(b^h*b^h), R.Reaches (R.drift h) x Z := by
  have big := c.large
  have d := R.base
  have len : R.U (D*h) ≤ b^h-1 := by
    have l : D*h/(2*D)<h := (Nat.div_lt_iff_lt_mul (by omega : 0<2*D)).mpr (by
      rw [Nat.mul_comm h,Nat.mul_assoc];omega)
    have : R.U (D*h)<b^h := R.powStrict l
    omega
  obtain ⟨v,hv⟩ := hc
  let Z := R.row h (b+1) (b^h) v
  have ready (x : Nat) (hx : x≤D*(b^h*b^h)) :
      R.Reaches (R.drift h) x Z ∧ v<(b^h:Nat) := by
    obtain ⟨y,hy,hr⟩ := c.through _ hx
    obtain ⟨z,tr,hz⟩ := c.last hy
    obtain ⟨a,r⟩ := hz 0 (by omega)
    have g := R.traceRun tr 0 (R.U (D*h)) (by omega)
    rw [Nat.zero_add,hv _ (hz _ len).1] at g
    rw [Nat.sub_zero,g] at r

    have w : R.W (D*h)<b^h := R.powStrict
      ((Nat.div_lt_iff_lt_mul (by omega : 0<5*D)).mpr
        (by rw [Nat.mul_comm h,Nat.mul_assoc];omega))
    rw [g] at a
    exact ⟨R.reachTrans hr r,by unfold Within at a;omega⟩
  refine ⟨Z,?_,fun x l => (ready _ l).1⟩
  have hv' := (ready 0 (Nat.zero_le _)).2
  have p := R.pow_pos h
  have m := Nat.le_mul_of_pos_left (b^h) p
  have a : b+3 < b^2 := by change _ < R.M;have := R.squareLarge;omega
  have u := Nat.mul_le_mul_right (b^h*b^h) (Nat.le_of_lt a)
  unfold Z row
  rw [show 2*h+2=h+h+2 by omega,Nat.pow_add,Nat.pow_add,
    Nat.mul_comm _ (b^2),Nat.add_mul,Nat.mul_assoc]
  rw [Nat.add_mul b 3] at u
  rw [Nat.add_mul b 1,Nat.one_mul]
  omega

end PowerFamily.Radix
