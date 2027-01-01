import Classification.General.RadixCarry

/-! A zero-lead inverse through the first half digit yields a bounded walk. On the lower half it can only rise, and on the upper half it can only fall. -/
namespace Classification.General.Radix

variable {b D e m α i j k n p h l x y u v t R a f z d w q r g J N M L i' s : Nat}

variable {c : Orbit b} {V : Nat → Nat}

def Move (b d z w : Nat) :=
  (2*d<b-1 ∧ ((d<z ∧ w=z) ∨ (z<d ∧ w=z+1))) ∨
  (b-1<2*d ∧ ((z<d+1 ∧ w=z) ∨ (d+1<z ∧ w+1=z)))

structure Walk (c : Orbit b) (i a n : Nat) (Z : Nat → Nat) : Prop where
  low : a-1≤Z 0
  high : Z 0≤a
  wrap : a≤c.atIndex i → Z 0=a-1 ∧ b-1+a≤2*c.atIndex i+1
  tight : a=c.atIndex i+1 → Z 0=a
  range : ∀ j≤n, 1≤Z j ∧ Z j<b-1
  step : ∀ j<n, Move b (c.back i (j+1)) (Z j) (Z (j+1))

theorem State.recover (hb : 257≤b) (h : State b a j f v z) :
    (b*(j+a)-(v+1+f))/(b-1)=z := by
  unfold State at h
  rw [show b*(j+a)-(v+1+f)=(b-1)*z by omega,Nat.mul_div_cancel_left _ (by omega)]

theorem change (hb : 257≤b) (ha : 6≤a) (limit : a+j≤b-1)
    (first : State b a j (c.back i j) v z) (bounds : 1≤z ∧ z<b-1)
    (small : x<b^2) (step : x+digits b x=v+(b-1)+a+(j+1))
    (mod : (x+c.back i (j+1))%(b-1)=(a-1+(j+1))%(b-1)) :
    ∃ w, State b a (j+1) (c.back i (j+1)) x w ∧
      (1≤w ∧ w<b-1) ∧ Move b (c.back i (j+1)) z w := by
  have h : 1≤c.back i (j+1) ∧ c.back i (j+1)<b-1 := c.bounds _
  rw [show a-1+(j+1)=j+a by omega] at mod
  rcases c.reverse_step i j with ⟨low,eq⟩|⟨high,eq⟩
  · obtain ⟨k,s,u⟩ := carry hb limit h (w:=z) first (by omega) small step mod
    exact ⟨_,s,by omega,.inl ⟨low,by omega⟩⟩
  have price : b-1≤(b-1)*z := Nat.le_mul_of_pos_right _ bounds.1
  obtain ⟨k,s,u⟩ := carry hb limit h (w:=z-1) first
    (by rw [Nat.mul_sub,Nat.mul_one];omega) small step mod
  exact ⟨_,s,by omega,.inr ⟨high,by omega⟩⟩

def cutoff (b : Nat) := b/2-2

theorem Inverse.walk (h : Inverse c i a N) (hb : 257≤b) (ha : 6≤a)
    (cap : 2*a≤b+4) (len : N≤cutoff b) :
    ∃ Z, Walk c i a N Z := by
  obtain ⟨f,ph,first,step⟩ := h
  unfold cutoff at len
  have rule (j : Nat) (lt : j<N) :
      f (j+1)+digits b (f (j+1))=f j+(b-1)+a+(j+1) := by
    have := step j lt
    rwa [digits_small (by omega) (j+1) (by omega)] at this
  have bound (j : Nat) (lt : j≤N) : f j≤b*(2*(j+1)) := by
    induction j with
    | zero => rw [show 2*(0+1)=2 by rfl,Nat.mul_two];omega
    | succ j ih =>
      have := rule j lt
      have := ih (by omega)
      rw [show 2*(j.succ+1)=2*(j+1)+2 by omega,Nat.mul_add,Nat.mul_two]
      omega
  let Z := fun j => (b*(j+a)-(f j+1+c.back i j))/(b-1)
  obtain ⟨z,init,low,high,wrap,tight⟩ := State.initial hb ha cap
    (c.bounds i) first (by rw [← c.rev_zero i];exact ph 0 (Nat.zero_le _))
  rw [← c.rev_zero i] at init
  have eq : Z 0=z := init.recover hb
  have next (j : Nat) (lt : j<N)
      (start : State b a j (c.back i j) (f j) (Z j)) (r : 1≤Z j ∧ Z j<b-1) :
      State b a (j+1) (c.back i (j+1)) (f (j+1)) (Z (j+1)) ∧
      (1≤Z (j+1) ∧ Z (j+1)<b-1) ∧ Move b (c.back i (j+1)) (Z j) (Z (j+1)) := by
    have tiny := Nat.lt_of_le_of_lt (bound (j+1) lt)
      (Nat.mul_lt_mul_of_pos_left (by omega : 2*(j+1+1)<b) (by omega : 0<b))
    rw [← Nat.pow_two] at tiny
    obtain ⟨w,valid,interval,move⟩ := change hb ha (by omega) start r tiny
      (rule j lt) (ph _ lt)
    rw [show Z (j+1)=w from valid.recover hb]
    exact ⟨valid,interval,move⟩
  have all (j : Nat) (l : j≤N) :
      State b a j (c.back i j) (f j) (Z j) ∧ 1≤Z j ∧ Z j<b-1 := by
    induction j with
    | zero => rw [eq];exact ⟨init,by omega⟩
    | succ j ih =>
      obtain ⟨val,r⟩ := ih (by omega)
      have now := next j l val r
      exact ⟨now.1,now.2.1⟩
  refine ⟨Z,by omega,by omega,by rwa [eq],by rwa [eq],fun _ l => (all _ l).2,?_⟩
  intro j lt
  have old := all j (Nat.le_of_lt lt)
  exact (next j lt old.1 old.2).2.2

end Classification.General.Radix
