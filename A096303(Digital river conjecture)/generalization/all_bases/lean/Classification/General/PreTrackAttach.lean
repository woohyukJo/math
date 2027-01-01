import Classification.General.PreTrackGuard

/-! A comparison word is started at a matched clock. A fresh fall
uses only the units-digit ceiling. The larger initial deficit is
handled once, before attachment. -/
namespace Classification.General.PreTrack

structure Follow (b g a q l hi : Nat) (p : Int) (z : Nat → Int) : Prop where
  price : Price b g a
  order : (meshExtra b+24) ≤ q
  short : 2*l+2 ≤ b
  stop : hi ≤ l*b^(meshExtra b+23)
  start : -1-z 0 ≤ ↑(radius b q)
  phase : ∀ t ≤ hi, Chart.Normal b a ⟨t,z t⟩ p
  pos : ∀ t < hi, 0 ≤ z t → Chart.positive b a t (z t).toNat ≤ z (t+1)
  neg : ∀ t < hi, z t < 0 → (-1-z t).toNat < b^q →
    z t+↑((b-1)*q : Nat)-1-↑(digits b (-1-z t).toNat)+↑a-↑(digits b t) ≤ z (t+1)

variable {b g a q l lo hi t u : Nat} {p : Int} {z : Nat → Int} {x : Nat → Nat}

theorem Price.early (h : Price b g a) (path : ExactPortion b g lo hi x)
    (entry : x lo ≤ (b-1)*(meshExtra b+24)+g) (left : lo ≤ t) (right : t ≤ hi) (time : t ≤ warm b) :
    x t < b^2 := by
  suffices x t ≤ (b-1)*(meshExtra b+24)+g+t*(2*(b-1)+g) by
    have := Nat.mul_le_mul_right (2*(b-1)+g) time
    have := h.launch
    omega
  induction t with
  | zero => rw [show 0=lo by omega]; omega
  | succ t ih =>
    by_cases eq : t+1=lo
    · rw [eq]; omega
    have prev := ih (by omega) (by omega) (by omega)
    have := Nat.mul_le_mul_right (2*(b-1)+g) (by omega : t ≤ warm b)
    have := h.launch
    have := path.growth h.hb (by omega) right (by omega : x t < b^2)
    rw [Nat.succ_mul t]
    omega

namespace Follow
variable (f : Follow b g a q l hi p z)
include f

theorem warmStart (room : warm b ≤ hi) : ∃ u ≤ warm b, 0 ≤ z u := by
  by_cases some : ∃ u ≤ warm b, 0 ≤ z u
  · exact some
  have neg (j : Nat) (small : j ≤ warm b) : z j < 0 :=
    Int.lt_of_not_ge (fun bad => some ⟨j,small,bad⟩)
  have pay (j : Nat) (small : j ≤ warm b) :
      4*(-1-z j)+3*↑(((b-1)*q)*j : Nat) ≤ 4*↑(radius b q) := by
    induction j with
    | zero => rw [Nat.mul_zero]; have := f.start; omega
    | succ j ih =>
      have prior := ih (by omega)
      have cost := f.price.earlyCost (by have := f.order;omega : 24≤q) small
        (by omega : (-1-z j).toNat ≤ radius b q)
      have size := safe_size f.price.base (by have := f.order;omega : 24≤q)
      have step := f.neg j (by omega) (neg j (by omega)) (by omega)
      rw [Nat.mul_succ]
      omega
  have := pay (warm b) (Nat.le_refl _)
  have := neg (warm b) (Nat.le_refl _)
  have := f.price.consume (by have := f.order;omega : 24≤q)
  omega

theorem fresh (initial : 0 ≤ z u) (left : u ≤ t) (right : t ≤ hi) :
    -1-z t ≤ ↑(bar b t) := by
  induction t with
  | zero => rw [show 0=u by omega]; omega
  | succ j ih =>
    by_cases eq : j+1=u
    · rw [eq]; omega
    have prev := ih (by omega) (by omega)
    have hb := f.price.base
    have cost := f.price.timeCost f.short (by have := f.stop; omega : j < l*b^(meshExtra b+23))
    have prior := bar_bounds hb j
    have now := bar_bounds hb (j+1)
    have extra := Nat.mul_le_mul_right (meshExtra b+24) (Nat.sub_le b 1)
    rw [Nat.mul_comm b] at extra
    by_cases pos : 0 ≤ z j
    · have step := f.pos j right pos
      unfold Chart.positive at step
      omega
    let v := (-1-z j).toNat
    have le : v ≤ bar b j := by unfold v; omega
    have enough := Nat.pow_le_pow_right (by omega : 0 < b)
      (by have := f.order; omega : 2 ≤ q)
    have := f.price.square
    have cap := Nat.mul_lt_mul_of_pos_right
      (by have := mesh_small hb;omega : meshExtra b+30<b) (by omega : 0<b)
    have step := f.neg j right (by omega) (by rw [Nat.pow_two] at enough;omega)
    have row := row_bound hb (Nat.lt_of_le_of_lt prior.2 cap) le
    have next := bar_next hb j
    have := Nat.mul_le_mul_left (b-1) f.order
    unfold v at row
    omega

theorem attach (run : ExactPortion b g lo hi x) (entry : x lo ≤ (b-1)*(meshExtra b+24)+g)
    (order : lo ≤ hi) (hit : l*b^(meshExtra b+24) ≤ x hi) (pos : 1 ≤ l) :
    ∃ j, lo ≤ j ∧ j ≤ hi ∧ ↑(x j) ≤ z j+↑(gap b a g) := by
  have width := f.price.width
  have room : warm b ≤ hi := by
    apply Nat.le_of_not_gt
    intro early
    have := f.price.early run entry order (Nat.le_refl _) (Nat.le_of_lt early)
    have hb := f.price.base
    have := Nat.le_mul_of_pos_left (b^(meshExtra b+24)) pos
    have := Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 2 ≤ (meshExtra b+24))
    omega
  obtain ⟨u,short,live⟩ := f.warmStart room
  by_cases late : u ≤ lo
  · have := f.fresh live late order
    have := bar_bounds f.price.base lo
    have := f.price.fast_entry
    exact ⟨lo,Nat.le_refl _,order,by omega⟩
  have := f.price.early run entry (by omega : lo ≤ u) (by omega) short
  exact ⟨u,by omega,by omega,by omega⟩

end Follow
end Classification.General.PreTrack
