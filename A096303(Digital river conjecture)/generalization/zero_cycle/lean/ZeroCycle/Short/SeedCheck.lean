import ZeroCycle.Short.Walk
namespace ZeroCycle.Short

def seedK (d : Nat) := d*(if d=5 then 5 else 6)-1

def tick (d i x : Nat) :=
  let A := 2*B d+2*d
  let p := if A≤x then x+ds (d+1) (x-A) else x+seedK d-ds (d+1) (A-1-x)
  if x≤3*B d ∧ ds (d+1) i≤p then p-ds (d+1) i else 4*B d

def walk (d t : Nat) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => walk d t n (tick d (t+n) x)

def member (d mask t x : Nat) : Bool :=
  if mask=0 then decide (2*d≤x ∧ x≤2*B d+2*(d+1)^2+4*d)
  else decide (x%d=t%d) && (mask >>> (x/d))%2 == 1

def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && every p n

theorem everyOk {p : Nat → Bool} {n : Nat} (h : every p n=true) (x : Nat) (l : x<n) :
    p x=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [every,Bool.and_eq_true] at h
    by_cases e : x=n
    · rw [e];exact h.1
    exact ih h.2 (by omega)

def seedCheck (d t n src dst : Nat) :=
  every (fun i =>
    let x := d*i+(t+n)%d
    let y := walk d t n x
    !member d src (t+n) x || (decide (y≤3*B d) && member d dst t y))
    (3*B d/d+1)

namespace Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem B_eq : ZeroCycle.Short.B D=R.B := by unfold B ZeroCycle.Short.B;rw [R.base]

theorem tickOk (i x : Nat) (hi : i<R.B) (l : tick D i x≤3*R.B) :
    x≤3*R.B ∧ (tick D i x:Int)-(2*R.B+2*D)=R.update (R.param R.k₀) 0 i ((x:Int)-(2*R.B+2*D)) := by
  have size := R.Llarge
  have q := R.squareLarge
  have t := R.Blarge
  have d := R.low
  simp only [tick,R.B_eq,← R.base] at l ⊢
  rw [R.ds_eq i (by omega)] at l ⊢
  unfold update
  rw [Nat.add_zero]
  by_cases h : (2*R.B+2*D)≤x
  · rw [if_pos h] at l ⊢
    split at l
    next p =>
      rw [if_pos p,if_pos (by omega : 0≤(x:Int)-(2*R.B+2*D)),
        show ((x:Int)-(2*R.B+2*D)).toNat=x-(2*R.B+2*D) by omega]
      rw [R.ds_eq (x-(2*R.B+2*D)) (by omega)] at p ⊢
      omega
    omega
  rw [if_neg h] at l ⊢
  split at l
  next p =>
    rw [if_pos p,if_neg (by omega : ¬0≤(x:Int)-(2*R.B+2*D)),show (-1-((x:Int)-(2*R.B+2*D))).toNat=(2*R.B+2*D)-1-x by omega]
    rw [R.ds_eq ((2*R.B+2*D)-1-x) (by omega)] at p ⊢
    have e : seedK D=R.param R.k₀ := rfl
    have := R.lowDigits 4 ((2*R.B+2*D)-1-x) (by omega)
    have := Nat.mul_le_mul_left D R.k₀_bounds.1
    have := R.param_eq (by have := R.k₀_bounds;omega : 0<R.k₀)
    omega
  omega

def SeedCert (v : Int) (t mask : Nat) := ∀ x≤3*R.B, x%D=t%D →
  member D mask t x=true → R.run (R.param R.k₀) 0 0 t ((x:Int)-(2*R.B+2*D))=v

theorem walkOk {t n x : Nat} (h : t+n≤R.B) (l : walk D t n x≤3*R.B) :
    x≤3*R.B ∧ R.run (R.param R.k₀) 0 0 (t+n) ((x:Int)-(2*R.B+2*D))=
      R.run (R.param R.k₀) 0 0 t ((walk D t n x:Int)-(2*R.B+2*D)) := by
  induction n generalizing x with
  | zero => exact ⟨l,rfl⟩
  | succ n ih =>
    rw [walk] at l ⊢
    obtain ⟨g,s⟩ := ih (by omega) l
    obtain ⟨u,e⟩ := R.tickOk _ _ (by omega) g
    refine ⟨u,?_⟩
    rw [← Nat.add_assoc,run,Nat.zero_add,← e,s]

theorem seedStep (d t n src dst : Nat) (eq : D=d) (ok : seedCheck d t n src dst=true)
    (nz : dst≠0) (len : t+n≤R.B) {v : Int} (c : R.SeedCert v t dst) : R.SeedCert v (t+n) src := by
  subst d
  intro x hx he u
  rw [← R.B_eq] at hx
  have z := everyOk ok (x/D) (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le R.dPos).mpr (Nat.le_trans (Nat.div_mul_le_self x D) hx)))
  simp only [← he,Nat.div_add_mod,u,Bool.not_true,Bool.false_or,Bool.and_eq_true,
    decide_eq_true_eq,R.B_eq] at z
  rw [(R.walkOk len z.1).2]
  exact c _ z.1 (by
    have r := z.2
    simp [member,nz] at r
    exact r.1) z.2

theorem seedFinal (d t src z : Nat) (eq : D=d)
    (ok : every (fun i => let x := d*i+t%d; !member d src t x || x==z) (3*ZeroCycle.Short.B d/d+1)=true) :
    R.SeedCert (R.run (R.param R.k₀) 0 0 t ((z:Int)-(2*R.B+2*D))) t src := by
  subst d
  intro x hx he u
  rw [← R.B_eq] at hx
  have a := everyOk ok (x/D) (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le R.dPos).mpr
    (Nat.le_trans (Nat.div_mul_le_self x D) hx)))
  simp only [← he,Nat.div_add_mod,u,Bool.not_true,Bool.false_or,beq_iff_eq] at a
  rw [a]

def Seed := ∃ v, R.SeedCert v R.B 0
end Radix
end ZeroCycle.Short
