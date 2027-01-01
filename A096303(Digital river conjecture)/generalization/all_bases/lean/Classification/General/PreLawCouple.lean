import Classification.General.PreLawCarry

/-! Tilt one high two-digit block. The first n low residues stay fixed and the last advances by b-1. -/
namespace Classification.General.PreNearby

variable {b m n e B k s U H i j N M : Nat} {A : Int} {f g h : Nat → Int}

def endAt (b : Nat) (A : Int) : Nat → Nat → Nat → Nat
  | 0,_,v => v
  | n+1,s,v => endAt b A n (s+1) (Chart.positive b A s v).toNat

theorem samples (b B : Nat) (A : Int) (n s v : Nat) :
    sample b B A (n+1) s v = sample b B A n s v ++ [endAt b A n s v%B] := by
  induction n generalizing s v with
  | zero => rfl
  | succ n ih => rw [sample,ih]; rfl

def probe (b B : Nat) (A : Int) (s n : Nat) (F : List Nat → Int) (k v : Nat) :=
  F (sample b B A n s v ++ [(endAt b A n s v+k)%B])

theorem couple (hb : 2 ≤ b) (j : Nat) (le : e ≤ j) (hn : 0 < n)
    (s v : Nat) (large : n*(A.natAbs+(s+n)) ≤ v)
    (F : List Nat → Int) (k : Nat) :
    pulse b j pick n (history b A n s v) * probe b (b^e) A s n F (k+(b-1)) v =
    pulse b j (other b) n (history b A n s (v+bump b j)) *
      probe b (b^e) A s n F k (v+bump b j) := by
  have dv : b^e ∣ bump b j := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow b le) _
  have md : (v+bump b j)%b^e=v%b^e := by
    rw [← Nat.add_mod_mod,Nat.mod_eq_zero_of_dvd dv,Nat.add_zero]
  induction n generalizing s v F with
  | zero => omega
  | succ n ih =>
    obtain ⟨nonneg,more⟩ := next hb large
    rw [history,history,pulse,pulse,masked hb]
    by_cases yes : tile b j v = pick n
    · have act := carry hb nonneg yes
      unfold probe
      simp only [sample,endAt,md,act,List.cons_append]
      rw [Int.mul_assoc,Int.mul_assoc]
      apply congrArg
      cases n with
      | zero =>
        simp only [pulse,history,sample,endAt,ite_true,List.nil_append]
        have eq (w : Nat) : (w+bump b j+(b-1)+k)%b^e=(w+(k+(b-1)))%b^e := by
          rw [show w+bump b j+(b-1)+k=w+(k+(b-1))+bump b j by omega,
            ← Nat.add_mod_mod,Nat.mod_eq_zero_of_dvd dv,Nat.add_zero]
        rw [eq]
      | succ n =>
        simp only [Nat.succ_ne_zero,if_false,Nat.add_zero]
        apply ih (by omega) (s+1) _ more (fun xs => F (v%b^e::xs))
        rw [← Nat.add_mod_mod,Nat.mod_eq_zero_of_dvd dv,Nat.add_zero]
    simp only [selectDigit,if_neg yes,Int.zero_mul]

theorem bias (hb : 2 ≤ b) (law : Flat b A s n) (hn : 0 < n) (e : Nat)
    (F : List Nat → Int) (lim : ∀ xs, (F xs).natAbs ≤ M) (k : Nat) :
    Close (probe b (b^e) A s n F (k+(b-1))) (probe b (b^e) A s n F k) := by
  have sq := Nat.mul_le_mul_right b hb
  have left := fluctuation (p:=pick) hb law (by intro i;unfold pick;split <;> omega) e
  have right := fluctuation (p:=other b) hb law (by intro i;unfold other pick;split <;> omega) e
  apply unbiased left right (M:=M) (fun _ => lim _) (fun _ => lim _)
  intro i
  let j := e+2*i
  have bound (p : Nat → Nat) (v u : Nat) :
      ((1+centered b A s n p j v)*probe b (b^e) A s n F u v).natAbs ≤ (b*b)^n*M := by
    rw [centered,show ∀ a:Int, 1+(a-1)=a by intro;omega,Int.natAbs_mul]
    apply Nat.mul_le_mul _ (lim _)
    rcases pulse.values b j p n (history b A n s v) with h|h <;> omega
  apply Close.couple (N:=n*(A.natAbs+(s+n))) (H:=bump b j) (fun v => bound pick v _)
    (fun v => bound (other b) v _)
  intro v large
  simp only [centered,show ∀ a:Int, 1+(a-1)=a by intro;omega]
  exact couple hb j (by unfold j;omega) hn s v large F k

end Classification.General.PreNearby
