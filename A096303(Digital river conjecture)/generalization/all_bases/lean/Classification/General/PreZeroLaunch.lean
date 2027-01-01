import Classification.General.PreZeroStable

/-!
A short ordinary suffix is automatic for sufficiently high zero-lead
hits, even when the early comparison uses a signed rule. The only
phase datum is the residue of the actual last input.
-/
namespace Classification.General.PreTail

def allowance (b a h : Nat) := (b-1)*(h+1)+a

/-- lo may be arbitrary, and the earlier part may be signed.
A negative input only needs to have a bounded next output. -/
structure Launch (r : Obstruction.Row) (a p h lo : Nat) (x : Nat → Int) : Prop where
  order : lo ≤ r.b^h
  entry : x lo ≤ ↑(r.b^h : Nat)
  below : ∀ t, lo ≤ t → t < r.b^h → x t < ↑(r.b*r.b^h : Nat)
  step : ∀ t, lo ≤ t → t < r.b^h → 0 ≤ x t →
    x (t+1) = Chart.positive r.b a t (x t).toNat
  restart : ∀ t, lo ≤ t → t < r.b^h → x t < 0 → x (t+1) ≤ ↑(allowance r.b a h)
  hit : (↑(r.b*r.b^h : Nat) : Int) ≤ x (r.b^h)
  last : residue r.b a (r.b^h-1) (x (r.b^h-1)) = ↑(phase r p 0)

def Room (b a L h : Nat) := (b-1+L+1)*allowance b a h < b^h

def Frequent (r : Obstruction.Row) (a p : Nat) : Prop :=
  ∀ N, ∃ h ≥ N, ∃ lo x, Launch r a p h lo x

variable {r : Obstruction.Row} {b a p h lo i t L : Nat}
  {x : Nat → Int}

theorem eventual_room (hb : 2 ≤ b) (a L : Nat) : ∃ N, ∀ h ≥ N, Room b a L h := by
  let len := b-1+L+1
  obtain ⟨N,room⟩ := affine_pow hb (len*(b-1)) (len*(b-1+a))
  refine ⟨N,?_⟩
  intro h hh
  rw [Room,allowance,Nat.mul_succ, Nat.add_assoc ((b-1)*h),Nat.mul_add,← Nat.mul_assoc]
  exact room h hh

namespace Launch

variable (z : Launch r a p h lo x)
include z

theorem gain (hr : r ∈ Obstruction.rows) (l : lo ≤ t) (u : t < r.b^h) :
    (x (t+1)).toNat ≤ (x t).toNat+allowance r.b a h := by
  by_cases neg : x t < 0
  · have := z.restart t l u neg
    omega
  have base := (Obstruction.row_radix hr).1
  have inRange : (x t).toNat < r.b^(h+1) := by
    have := z.below t l u
    rw [Nat.pow_succ']
    omega
  have := digits_power_bound (by omega) inRange
  have step := z.step t l u (by omega)
  unfold Chart.positive at step
  unfold allowance
  omega

theorem travel (hr : r ∈ Obstruction.rows) (l : lo ≤ t) (u : t ≤ r.b^h) :
    r.b*r.b^h ≤ (x t).toNat + (r.b^h-t)*allowance r.b a h := by
  have bound (n : Nat) (live : t+n ≤ r.b^h) :
      (x (t+n)).toNat ≤ (x t).toNat+n*allowance r.b a h := by
    induction n with
    | zero => simp
    | succ n ih =>
      have prev := ih (by omega)
      have step := z.gain hr (by omega : lo ≤ t+n) live
      rw [Nat.succ_mul,← Nat.add_assoc]
      omega
  have top := bound (r.b^h-t) (by omega)
  rw [Nat.add_sub_of_le u] at top
  have := z.hit
  omega

theorem high (hr : r ∈ Obstruction.rows) (room : Room r.b a L h) (l : lo ≤ t)
    (u : t ≤ r.b^h) (near : r.b^h ≤ t+(r.b-1+L+1)) : ↑(r.b^h : Nat) < x t := by
  have base := (Obstruction.row_radix hr).1
  have large := Nat.mul_le_mul_right (r.b^h) (by omega : 2 ≤ r.b)
  have cap := z.travel hr l u
  have small := Nat.mul_le_mul_right (allowance r.b a h) (by omega : r.b^h-t ≤ r.b-1+L+1)
  unfold Room at room
  omega

theorem suffix (hr : r ∈ Obstruction.rows) (room : Room r.b a L h) :
    Suffix r a p L := by
  let T := r.b^h
  let d := r.b-1
  let first := T-(d+L+1)
  have order := z.order
  have start : lo ≤ first := by
    apply Nat.le_of_not_gt
    intro tooLate
    have := z.high hr room (Nat.le_refl _) order (by unfold first T d at tooLate; omega)
    have := z.entry
    omega
  have long : lo+d+L+1 ≤ T := by
    apply Nat.le_of_not_gt
    intro short
    have := z.high hr room (Nat.le_refl _) order (by unfold T d at short; omega)
    have := z.entry
    omega
  have late (j : Nat) (l : first ≤ j) (u : j < T) : 0 ≤ x j := by
    have large := z.high hr room (by omega : lo ≤ j) (Nat.le_of_lt u)
      (by unfold first T d at l; omega)
    omega
  have ok : first+d+L=T-1 := by unfold first; omega
  have initial :
      ∃ i, residue r.b a (first+d) (x (first+d)) = ↑(2^i*r.x%(r.b-1) : Nat) := by
    apply stable_after (p:=p) (L:=L) hr
    · intro j l u
      have small : j < T := by change j < first+d+L at u; omega
      have pos := late j l small
      exact ⟨pos,z.step j (by omega) small pos⟩
    rw [ok]
    exact z.last
  refine ⟨h,first+d,x,⟨?_,?_,z.hit,initial,z.last⟩,?_⟩
  · intro j l u
    exact ⟨late j (by omega) u,z.below j (by omega) u⟩
  · intro j l u
    exact z.step j (by omega) u (late j (by omega) u)
  change first+d+L+1 ≤ T
  omega

theorem inverse (hr : r ∈ Obstruction.rows) (pos : 1 ≤ a) (room : Room r.b a L h) :
    Inverse r a p L := by
  obtain ⟨_,_,_,path,size⟩ := z.suffix hr room
  exact path.inverse hr pos size

end Launch

theorem supported_of_launches (hr : r ∈ Obstruction.rows) (pos : 1 ≤ a)
    (all : ∀ p, prev r i p → Frequent r a p) : Supported r i a := by
  have hb := (Obstruction.row_radix hr).1
  obtain ⟨N,room⟩ := eventual_room (by omega : 2 ≤ r.b) a (80*r.b)
  apply supported_of_zeroes hr pos
  intro p hp
  obtain ⟨h,hh,_,_,path⟩ := all p hp N
  exact path.suffix hr (room h hh)

end Classification.General.PreTail
