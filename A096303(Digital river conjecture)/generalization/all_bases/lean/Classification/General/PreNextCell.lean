import Classification.General.PreNextContact

/-! Propagation through one signed cell. At the end the positive
excess is within the quadratic launch budget, and the deficit is
within the signed allowance for the smaller order. -/
namespace Classification.General.PreNext

structure Start (b k q : Nat) (x : Nat → Int) : Prop where
  low : -(3:Int)*↑((b-1)*origin k q:Nat) ≤ 2*piece b k q x 0
  high : piece b k q x 0 ≤ ↑(if q=0 then entry (k+1) else entry k)

structure Cell (b k q : Nat) (x : Nat → Int) : Prop where
  safe : ∀ t ≤ b^k, -↑(b^(k+1):Nat) < piece b k q x t
  cap : ∀ t ≤ b^k, piece b k q x t ≤ ↑(b^(k+1):Nat)+↑(entry k)
  low : -(3:Int)*↑((b-1)*(k+1):Nat) ≤ 2*(piece b k q x (b^k)-↑(b^(k+1):Nat))

variable {b a k T W q t : Nat} {allow : Int → Prop} {p : Int} {x : Nat → Int}

theorem origin_eq (k q : Nat) : origin k q=k+1 ∨ origin k q=k+1+1 := by
  unfold origin
  split <;> omega

namespace Stage
variable (s : Stage b a allow T W k)
include s

theorem shield (run : Launch b a (k+1) p x) (hq : q < b)
    (start : Start b k q x) (time : t ≤ b^k) : -↑(b^(k+1):Nat) < piece b k q x t := by
  have sizes := s.sizes
  let F := 2*((b-1)*(k+2))
  have wide : F+F/2 < b^(k+1) := by unfold F; omega
  have order := origin_eq k q
  have len := Nat.mul_le_mul_left (b-1) (by omega : origin k q ≤ k+2)
  have low : -↑F ≤ piece b k q x 0 := by
    have := start.low
    unfold F
    omega
  have := (run.control s.hb hq).safe s.hb (s.reverse F (by unfold F; omega))
    (Nat.le_of_lt wide) low (Nat.le_refl _) (Nat.zero_le t) time
  omega

theorem hold (run : Launch b a (k+1) p x) (hq : q < b)
    (hit : ↑(b^(k+1):Nat) ≤ piece b k q x t) :
    ∀ u, t ≤ u → u ≤ b^k →
      -(3:Int)*↑((b-1)*(k+1):Nat) ≤ 2*(piece b k q x u-↑(b^(k+1):Nat)) := by
  intro u l r
  have sizes := s.sizes
  have := (run.after s.hb hq t).safe s.hb (s.reverse _ (Nat.le_refl _))
    (by omega) (by omega) (Nat.le_refl _) l r
  omega

private theorem extend_hit (run : Launch b a (k+1) p x) (hq : q < b)
    (endpt : ↑(b^(k+1):Nat) ≤ piece b k q x t)
    (lag : b^k-t ≤ T) (gain : piece b k q x t ≤ ↑(b^(k+1):Nat)+↑W+↑(jump b a k)) :
    ∀ u, t ≤ u → u ≤ b^k → piece b k q x u ≤ ↑(b^(k+1):Nat)+↑(entry k) := by
  intro u l r
  have size := s.sizes
  have estimate (j : Nat) (left : t ≤ j) (right : j ≤ b^k) :
      piece b k q x j ≤ ↑(b^(k+1):Nat)+↑W+↑(jump b a k)+↑((j-t)*jump b a k:Nat) := by
    induction j with
    | zero => rw [show 0=t by omega]; omega
    | succ j ih =>
      by_cases last : j+1=t
      · rw [last]; omega
      have prev := ih (by omega) (by omega)
      have delta := Nat.mul_le_mul_right (jump b a k) (by omega : j-t ≤ T)
      have := s.hold run hq endpt j (by omega) (by omega)
      have step := (run.drift s.hb hq (by omega : j < b^k) (by omega)).2 (by omega)
      rw [show j+1-t=j-t+1 by omega,Nat.succ_mul (j-t)]
      omega
  have := estimate u l r
  have := Nat.mul_le_mul_right (jump b a k) (by omega : u-t ≤ T)
  omega

theorem cell (run : Launch b a (k+1) p x) (ok : allow p) (hq : q < b)
    (start : Start b k q x) : Cell b k q x := by
  have sizes := s.sizes
  have ord := origin_eq k q
  have safe : ∀ t ≤ b^k, -↑(b^(k+1):Nat) < piece b k q x t :=
    fun _ le => s.shield run hq start le
  have steps (u : Nat) (le : u ≤ b^k) (low : ∀ j < u, piece b k q x j < ↑(b^(k+1):Nat)) :
      Run b (origin k q) a u (piece b k q x) :=
    fun t lt => run.local_step s.hb hq (by omega) (Int.le_of_lt (safe t (by omega))) (low _ lt)
  have norm := run.child s.hb (Nat.le_of_lt hq)
  have fine := s.rot _ (Nat.dvd_mul_left _ q) p ok
  have entryBound : piece b k q x 0 ≤ ↑((k+1)*(k+1):Nat) := by
    have bound := start.high
    have := s.next_entry
    split at bound <;> omega
  have endpoint : ∀ u ≤ b^k, piece b k q x u ≤ ↑(b^(k+1):Nat)+↑(entry k) := by
    intro u le
    by_cases attained : ↑(b^(k+1):Nat) ≤ piece b k q x u
    · let z := nat (piece b k q x)
      have low : z 0 < b^(k+1) := by unfold z nat; omega
      have high : b^(k+1) ≤ z u := by unfold z nat; omega
      obtain ⟨i,_,last,hit,prior⟩ := WidePrice.crossing (Nat.zero_le _) low high
      have stop : i ≤ b^k := by omega
      have first : ∀ t < i, piece b k q x t < ↑(b^(k+1):Nat) :=
        fun t lt => by have := prior t (Nat.zero_le _) lt; unfold z nat at this; omega
      have got : ↑(b^(k+1):Nat) ≤ piece b k q x i := by unfold z nat at hit; omega
      obtain ⟨lag,gain⟩ := s.hit (by omega : origin k q ≤ k+2) entryBound fine norm
        (steps i stop first) stop first got
      exact s.extend_hit run hq got lag gain u last le
    omega
  refine ⟨safe,endpoint,?_⟩
  by_cases crossed : ∃ j < b^k, ↑(b^(k+1):Nat) ≤ piece b k q x j
  · obtain ⟨j,lt,high⟩ := crossed
    exact s.hold run hq high _ (by omega) (Nat.le_refl _)
  have low : ∀ j < b^k, piece b k q x j < ↑(b^(k+1):Nat) :=
    fun j lt => Int.lt_of_not_ge (fun bad => crossed ⟨j,lt,bad⟩)
  have lower := s.lower ord fine norm start.low entryBound (steps _ (Nat.le_refl _) low) low
  rw [Nat.add_sub_cancel] at lower
  omega

end Stage
end Classification.General.PreNext
