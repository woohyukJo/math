import Classification.General.PreLawBlock

/-! A mean-zero test of the residue string has negligible interval mean. This formulation avoids a separate convergence theory. -/
namespace Classification.General.PreNearby

variable {b m n e B k s U H i j N M : Nat} {A : Int} {f g h : Nat → Int}

def Flat (b : Nat) (A : Int) (s n : Nat) :=
  ∀ e : Nat, ∀ F : List Nat → Int, ∀ M : Nat, (∀ xs, (F xs).natAbs ≤ M) →
    cube (b^e) n F=0 → Tiny (fun v => F (sample b (b^e) A n s v))

variable {p : Nat → Nat}

theorem pulse.values (b j : Nat) (p : Nat → Nat) (n : Nat) (xs : List Nat) :
    pulse b j p n xs=0 ∨ pulse b j p n xs=↑((b*b)^n:Nat) := by
  induction n generalizing xs with
  | zero => right; simp [pulse]
  | succ n ih =>
    cases xs with
    | nil => exact .inl rfl
    | cons x xs =>
      rw [pulse,selectDigit,Nat.pow_succ',Int.ofNat_mul]
      rcases ih xs with h|h <;> rw [h] <;> split <;> simp

theorem pulse.mod (le : j+2 ≤ e) (p : Nat → Nat) (n : Nat) (xs : List Nat) :
    pulse b j p n (bottom b e xs)=pulse b j p n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      have h := ih xs
      simp only [pulse,bottom,List.map_cons,selectDigit,tile,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow b le)] at *
      rw [h]

def history (b : Nat) (A : Int) : Nat → Nat → Nat → List Nat
  | 0,_,_ => []
  | n+1,s,v => v::history b A n (s+1) (Chart.positive b A s v).toNat

theorem pulse.sample_mod (le : j+2 ≤ e) (p : Nat → Nat) (n s v : Nat) :
    pulse b j p n (sample b (b^e) A n s v) = pulse b j p n (history b A n s v) := by
  induction n generalizing s v with
  | zero => rfl
  | succ n ih =>
    simp only [pulse,sample,history,selectDigit,tile,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow b le)]
    rw [ih]

def centered (b : Nat) (A : Int) (s n : Nat) (p : Nat → Nat) (j v : Nat) :=
  pulse b j p n (history b A n s v)-1

theorem product (hb : 2 ≤ b) (digits : ∀ k, p k < b*b) (sep : i+2 ≤ j) :
    cube (b^(j+2)) n (fun xs => (pulse b i p n xs-1)*(pulse b j p n xs-1)) = 0 := by
  let F := fun xs => pulse b i p n xs - 1
  have mean := conditional hb digits n j F
  simp only [F,pulse.mod sep] at mean
  have eq (xs) : (pulse b i p n xs-1)*(pulse b j p n xs-1) =
      pulse b j p n xs*(pulse b i p n xs-1)-(pulse b i p n xs-1) := by
    rw [Int.mul_sub,Int.mul_one,Int.mul_comm]
  simp only [eq,cube.sub,mean,Int.sub_self]

theorem fluctuation (hb : 2 ≤ b) (law : Flat b A s n)
    (digits : ∀ k, p k < b*b) (e : Nat) :
    Orth ((b*b)^n+1) (fun i => centered b A s n p (e+2*i)) := by
  have point (j xs) : (pulse b j p n xs-1).natAbs ≤ (b*b)^n+1 := by
    rcases pulse.values b j p n xs with h|h <;> omega
  constructor
  · exact fun _ _ => point _ _
  intro i j lt
  have sep : e+2*i+2 ≤ e+2*j := by omega
  have step := law (e+2*j+2)
    (fun xs => (pulse b (e+2*i) p n xs-1)*(pulse b (e+2*j) p n xs-1))
    (((b*b)^n+1)*((b*b)^n+1))
    (fun xs => by rw [Int.natAbs_mul];exact Nat.mul_le_mul (point _ _) (point _ _))
    (product hb digits sep)
  apply step.eq
  intro v
  dsimp only
  rw [pulse.sample_mod (by omega : e+2*i+2 ≤ e+2*j+2),pulse.sample_mod (Nat.le_refl _)]
  rfl

end Classification.General.PreNearby
