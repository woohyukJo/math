/- Standalone arithmetic certificates for round 2. Lean 4.19.0 core.
   This file checks the concrete computations, not the global implication. -/
namespace Round2

def digits : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => if x = 0 then 0 else x % 2 + digits n (x / 2)

def s (x : Nat) := digits x x

theorem digits_stable (x : Nat) : ∀ n, x ≤ n → digits n x = s x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro n hn
    cases x with
    | zero => cases n <;> rfl
    | succ x =>
      cases n with
      | zero => omega
      | succ n =>
        unfold s
        simp only [digits, Nat.succ_ne_zero, if_false]
        rw [ih ((x+1)/2) (by omega) n (by omega), ih ((x+1)/2) (by omega) x (by omega)]

theorem s_step (x : Nat) : s x = x % 2 + s (x / 2) := by
  rw [← digits_stable x (x+1) (by omega), digits]
  split
  · subst x; rfl
  · rw [digits_stable (x/2) x (by omega)]

def F (x : Nat) := x + s x

def G : Nat → Nat
  | 0 => 0
  | x+1 => max (G x) (F (x+1))

def down (step : Nat → Nat → Nat) (c : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | j+1, x =>
    let y := step x (c + s j)
    y :: down step c j y

def up (h c : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | j+1, i, x =>
    let y := max h (G x - (c + s i))
    y :: up h c j (i+1) y

def r (x cost : Nat) := max 17 (G x - cost)
def p (x cost : Nat) := max 3 (max 6 (1 + G x) - cost)

set_option maxHeartbeats 4000000

theorem small :
    (List.range 25).map F =
      [0,2,3,5,5,7,8,10,9,11,12,14,14,16,17,19,17,19,20,22,22,24,25,27,26] := by
  decide +kernel

theorem reverse_words :
    down r 1 4 18 = [17,17,17,18] ∧
    down r 0 4 18 = [18,19,21,24] ∧
    down p 1 8 5 = [4,3,3,4,3,4,4,5] ∧
    down p 0 8 5 = [5,6,7,10,11,14,17,20] := by
  decide +kernel

theorem forward_words :
    up 21 0 8 0 21 = [24,26,28,29,32,34,34,33] ∧
    up 21 1 8 0 34 = [35,36,36,35,36,35,35,34] ∧
    up 21 4 8 0 34 = [32,31,31,30,29,27,25,21] ∧
    up 45 0 8 0 45 = [49,51,54,56,59,62,65,66] ∧
    up 45 1 8 0 66 = [68,68,68,67,68,67,67,66] ∧
    up 45 6 8 0 66 = [63,62,60,56,53,49,45,45] := by
  decide +kernel

def localStep (i : Nat) (z : Int) : Int :=
  if z < 0 then (s i : Int) - 1 - F (-1-z).toNat
  else (F z.toNat : Int) + s i - 13

def series : List (List Int) :=
  [[-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6],
   [-6,-4,-3,-1,1,2,3,4,6], [-3,-2,0,2,3,4,7], [-6,-3,-1,3,4],
   [0,4,7], [-5,0,5], [-4,3], [-2,0], [-6,4], [-1]]

def follows (i : Nat) : List (List Int) → Bool
  | [] => false
  | [last] => last == [-1] && i == 3987
  | xs :: ys :: rest => xs.all (fun z => ys.contains (localStep i z)) &&
      follows (i+1) (ys :: rest)

theorem sync : follows 3978 series = true := by
  decide +kernel

def run : Nat → Nat → Int → Int
  | 0, _, z => z
  | n+1, i, z => run n (i+1) (localStep i z)

theorem sound (tail : List (List Int)) (i : Nat) (xs : List Int)
    (ok : follows i (xs :: tail) = true) (z : Int) (hz : z ∈ xs) :
    run tail.length i z = -1 := by
  induction tail generalizing i xs z with
  | nil =>
    simp only [follows, Bool.and_eq_true, beq_iff_eq] at ok
    rw [ok.1] at hz
    exact List.mem_singleton.mp hz
  | cons ys tail ih =>
    rw [follows, Bool.and_eq_true] at ok
    exact ih (i+1) ys ok.2 (localStep i z)
      (by simpa using List.all_eq_true.mp ok.1 z hz)

theorem merge (z : Int) (lo : -6 ≤ z) (hi : z ≤ 6) :
    run 9 3978 z = -1 := by
  have h : z ∈ [-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  exact sound _ _ _ sync z h

#print axioms s_step
#print axioms small
#print axioms reverse_words
#print axioms forward_words
#print axioms sync
#print axioms merge

-- u is the next coordinate before subtracting a + s(t).
def env (x u : Int) : Prop :=
  (x ≤ 13 → u ≤ 16 ∧ u ≠ 13 ∧ u ≠ 15) ∧
  (x ≤ 16 → x ≠ 15 → u ≤ 17) ∧
  (x ≤ 16 → x ≠ 13 → u ≠ 16) ∧
  (x ≤ 17 → u ≤ 19) ∧
  (x ≤ 18 → u ≤ 20 ∧ u ≠ 18)

instance (x u : Int) : Decidable (env x u) := by unfold env; infer_instance

theorem env_ok (x u : Int)
    (h : if x < 0 then u ≤ 12 else u = F x.toNat) : env x u := by
  by_cases hneg : x < 0
  · rw [if_pos hneg] at h
    unfold env; omega
  rw [if_neg hneg] at h
  by_cases hbig : x > 18
  · unfold env; omega
  have tab : ∀ i : Fin 19, env (i.val : Int) (F i.val) := by decide +kernel
  have e := tab ⟨x.toNat, by omega⟩
  change env (x.toNat : Int) (F x.toNat) at e
  rwa [show (x.toNat : Int) = x by omega, ← h] at e

theorem cap16 (x : Nat → Int) (a : Int) (ha : 0 ≤ a) (h0 : x 0 ≤ 13)
    (step : ∀ t, t < 16 →
      if x t < 0 then x (t+1) + a + s t ≤ 12
      else x (t+1) + a + s t = F (x t).toNat) :
    x 16 ≤ 13 := by
  have h (t : Nat) (ht : t < 16) := env_ok _ _ (step t ht)
  have h4 : x 4 ≤ 17 := by
    have u0 := (h 0 (by decide)).1 h0
    have u1 := h 1 (by decide)
    have u2 := h 2 (by decide)
    have u3 := h 3 (by decide)
    rw [show (0 : Nat) + 1 = 1 by rfl, show s 0 = 0 by decide +kernel] at u0
    rw [show (1 : Nat) + 1 = 2 by rfl, show s 1 = 1 by decide +kernel] at u1
    rw [show (2 : Nat) + 1 = 3 by rfl, show s 2 = 1 by decide +kernel] at u2
    rw [show (3 : Nat) + 1 = 4 by rfl, show s 3 = 2 by decide +kernel] at u3
    by_cases hzero : a = 0
    · have q : x 1 ≤ 16 ∧ x 1 ≠ 13 ∧ x 1 ≠ 15 := by omega
      have b := u1.2.1 q.1 q.2.2
      have c := u1.2.2.1 q.1 q.2.1
      have r : x 2 ≤ 16 ∧ x 2 ≠ 15 := by omega
      have e := u2.2.1 r.1 r.2
      have w : x 3 ≤ 16 := by omega
      have f := u3.2.2.2.1 (by omega)
      omega
    · have q : x 1 ≤ 15 := by omega
      have b := u1.2.2.2.1 (by omega)
      have r : x 2 ≤ 17 := by omega
      have c := u2.2.2.2.1 r
      have w : x 3 ≤ 17 := by omega
      have e := u3.2.2.2.1 w
      omega
  have h5 : x 5 ≤ 18 := by
    have u := (h 4 (by decide)).2.2.2.1 h4
    rw [show (4 : Nat) + 1 = 5 by rfl, show s 4 = 1 by decide +kernel] at u
    omega
  have h6 : x 6 ≤ 18 := by
    have u := (h 5 (by decide)).2.2.2.2 h5
    rw [show (5 : Nat) + 1 = 6 by rfl, show s 5 = 2 by decide +kernel] at u
    omega
  have h7 : x 7 ≤ 18 := by
    have u := (h 6 (by decide)).2.2.2.2 h6
    rw [show (6 : Nat) + 1 = 7 by rfl, show s 6 = 2 by decide +kernel] at u
    omega
  have h8 : x 8 ≤ 17 := by
    have u := (h 7 (by decide)).2.2.2.2 h7
    rw [show (7 : Nat) + 1 = 8 by rfl, show s 7 = 3 by decide +kernel] at u
    omega
  have h9 : x 9 ≤ 18 := by
    have u := (h 8 (by decide)).2.2.2.1 h8
    rw [show (8 : Nat) + 1 = 9 by rfl, show s 8 = 1 by decide +kernel] at u
    omega
  have h10 : x 10 ≤ 18 := by
    have u := (h 9 (by decide)).2.2.2.2 h9
    rw [show (9 : Nat) + 1 = 10 by rfl, show s 9 = 2 by decide +kernel] at u
    omega
  have h11 : x 11 ≤ 18 := by
    have u := (h 10 (by decide)).2.2.2.2 h10
    rw [show (10 : Nat) + 1 = 11 by rfl, show s 10 = 2 by decide +kernel] at u
    omega
  have h12 : x 12 ≤ 17 := by
    have u := (h 11 (by decide)).2.2.2.2 h11
    rw [show (11 : Nat) + 1 = 12 by rfl, show s 11 = 3 by decide +kernel] at u
    omega
  have u12 := h 12 (by decide)
  have u13 := h 13 (by decide)
  have u14 := h 14 (by decide)
  have u15 := h 15 (by decide)
  rw [show (12 : Nat) + 1 = 13 by rfl, show s 12 = 2 by decide +kernel] at u12
  rw [show (13 : Nat) + 1 = 14 by rfl, show s 13 = 3 by decide +kernel] at u13
  rw [show (14 : Nat) + 1 = 15 by rfl, show s 14 = 3 by decide +kernel] at u14
  rw [show (15 : Nat) + 1 = 16 by rfl, show s 15 = 4 by decide +kernel] at u15
  have b := u12.2.2.2.1 h12
  have c := (u12.2.2.2.2 (by omega)).2
  have d := u13.2.2.2.1 (by omega)
  have e := (u13.2.2.2.2 (by omega)).2
  have b15 : x 15 ≤ 14 := by
    by_cases hzero : a = 0
    · have f := u14.2.1 (by omega) (by omega)
      omega
    · have low : x 14 ≤ 14 := by
        by_cases ha1 : a = 1
        · have f := u13.2.1 (by omega) (by omega)
          omega
        · omega
      have g := u14.2.1 (by omega) (by omega)
      omega
  have j := u15.2.1 (by omega) (by omega)
  omega

#print axioms cap16
end Round2
