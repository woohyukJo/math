import Classification.General.PreNearbySound

/-! Uniform interval averages at fixed radix. The tolerance is the reciprocal of an integer. All estimates use integer sums. -/
namespace Classification.General.PreNearby

variable {b m n e B k s U H i j N M : Nat} {A : Int} {f g h : Nat → Int}

def mass (f : Nat → Int) (x t : Nat) := total (fun j => f (x+j)) t

def Tiny (f : Nat → Int) := ∀ k : Nat, ∃ N, ∀ x t : Nat, N ≤ t →
  k*(mass f x t).natAbs ≤ t

def Close (f g : Nat → Int) := Tiny (fun x => f x-g x)

theorem mass.add (f g : Nat → Int) (x t : Nat) :
    mass (fun v => f v+g v) x t = mass f x t + mass g x t :=
  total.add _ _ _
theorem mass.sub (f g : Nat → Int) (x t : Nat) :
    mass (fun v => f v-g v) x t = mass f x t - mass g x t :=
  total.sub _ _ _
theorem mass.mul (c : Int) (f : Nat → Int) (x t : Nat) :
    mass (fun v => c*f v) x t = c*mass f x t :=
  total.mul _ _ _
theorem mass.const (c : Int) (x t : Nat) : mass (fun _ => c) x t = ↑t*c :=
  total.const _ _
theorem mass.join (f : Nat → Int) (x t u : Nat) :
    mass f x (t+u) = mass f x t + mass f (x+t) u := by
  simp only [mass,total.partition f]
  rw [total.partition]
  simp only [Nat.add_assoc]
theorem mass.bound (lim : ∀ x, (f x).natAbs ≤ M) (x t : Nat) : (mass f x t).natAbs ≤ t*M := by
  induction t with
  | zero => simp [mass,total]
  | succ t ih =>
    have step : mass f x (t+1) = mass f x t + f (x+t) := rfl
    rw [step,Nat.succ_mul]
    have := lim (x+t)
    omega

theorem Tiny.add (a : Tiny f) (b' : Tiny g) : Tiny (fun x => f x+g x) := by
  intro k
  obtain ⟨m,h₁⟩ := a (2*k)
  obtain ⟨n,h₂⟩ := b' (2*k)
  refine ⟨m+n,?_⟩
  intro x t ht
  have one := h₁ x t (by omega)
  have two := h₂ x t (by omega)
  rw [Nat.mul_assoc] at one two
  rw [mass.add]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _))
  rw [Nat.mul_add]; omega

theorem Tiny.scale (a : Tiny f) (c : Int) : Tiny (fun x => c*f x) := by
  intro k
  obtain ⟨N,ok⟩ := a (k*c.natAbs)
  exact ⟨N,fun x t ht => by rw [mass.mul,Int.natAbs_mul,← Nat.mul_assoc]; exact ok _ _ ht⟩

theorem Tiny.cancel (c : Nat) (p : 0 < c) (a : Tiny (fun x => (c:Int)*f x)) : Tiny f := by
  intro k
  obtain ⟨N,ok⟩ := a k
  refine ⟨N,?_⟩
  intro x t ht
  have := ok x t ht
  rw [mass.mul,Int.natAbs_mul,Int.natAbs_ofNat] at this
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ p)) this

theorem Tiny.eq (a : Tiny f) (eq : ∀ x, f x=g x) : Tiny g := funext eq ▸ a

theorem Close.same (eq : ∀ x, f x=g x) : Close f g := by
  intro k
  exact ⟨0,fun x t _ => by simp only [eq,Int.sub_self,mass.const,Int.mul_zero];simp⟩

theorem Close.symm (a : Close f g) : Close g f :=
  (Tiny.scale a (-1)).eq (by intro;omega)
theorem Close.trans (a : Close f g) (b' : Close g h) : Close f h :=
  (Tiny.add a b').eq (by intro;omega)

theorem Close.couple (lim : ∀ x, (f x).natAbs ≤ M) (lim' : ∀ x, (g x).natAbs ≤ M)
    (eq : ∀ x, N ≤ x → f x=g (x+H)) : Close f g := by
  intro k
  refine ⟨N+k*(2*(N*M)+2*(H*M)),?_⟩
  intro x t ht
  rw [mass.sub]
  have link : mass f (x+N) (t-N)=mass g (x+H+N) (t-N) := by
    apply total.congr
    intro j _
    rw [eq _ (by omega),show x+N+j+H=x+H+N+j by omega]
  have one := mass.join f x N (t-N)
  have two := mass.join g (x+H) N (t-N)
  rw [Nat.add_sub_of_le (by omega : N ≤ t)] at one two
  have three := mass.join g x H t
  rw [Nat.add_comm H t,mass.join] at three
  have := mass.bound lim x N
  have := mass.bound lim' (x+H) N
  have := mass.bound lim' x H
  have := mass.bound lim' (x+t) H
  exact Nat.le_trans (Nat.mul_le_mul_left k (by omega :
    (mass f x t-mass g x t).natAbs ≤ 2*(N*M)+2*(H*M))) (by omega)

theorem Tiny.sum (F : Nat → Nat → Int) (all : ∀ i < n, Tiny (F i)) :
    Tiny (fun x => total (fun i => F i x) n) := by
  induction n with
  | zero => exact Close.same (f:=fun _ => 0) (g:=fun _ => 0) (fun _ => rfl)
  | succ n ih => exact (ih (fun i l => all _ (by omega))).add (all n (by omega))

end Classification.General.PreNearby
