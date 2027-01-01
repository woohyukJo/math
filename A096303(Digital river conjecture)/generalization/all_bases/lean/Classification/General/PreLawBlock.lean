import Classification.General.PreLawAverage

/-! Select a prescribed two-digit block at each of the first n positions. Its normalized indicator has mean one even after the lower digits have been fixed. -/
namespace Classification.General.PreNearby

variable {b m n e B k s U H i j N M : Nat} {A : Int} {f g h : Nat → Int}

def tile (b j v : Nat) := v%b^(j+2)/b^j
def selectDigit (b j a v : Nat) : Int := if tile b j v = a then ↑(b*b:Nat) else 0

def pulse (b j : Nat) (pick : Nat → Nat) : Nat → List Nat → Int
  | 0,_ => 1
  | _+1,[] => 0
  | n+1,v::xs => selectDigit b j (pick n) v * pulse b j pick n xs

variable {pick : Nat → Nat}

theorem single (m a : Nat) (u : Int) :
    total (fun i => if i=a then u else 0) m = if a < m then u else 0 := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [total,ih]
    split <;> split <;> split <;> omega

theorem cube.mul (B n : Nat) (f : List Nat → Int) (a : Int) :
    cube B n (fun xs => a*f xs) = a*cube B n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [cube,cube,← total.mul];exact total.congr (fun _ _ => ih _)

theorem cube.sub (B n : Nat) (f g : List Nat → Int) :
    cube B n (fun xs => f xs-g xs)=cube B n f-cube B n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [cube,cube,cube,← total.sub];exact total.congr (fun _ _ => ih _ _)

theorem pick_mean (hb : 2 ≤ b) {a : Nat} (ha : a < b*b) (j : Nat) (f : Nat → Int) :
    total (fun v => selectDigit b j a v*f (v%b^j)) (b^(j+2)) =
    total (fun v => f (v%b^j)) (b^(j+2)) := by
  have split : b^(j+2)=b*b*b^j := by rw [Nat.pow_add,Nat.pow_two, Nat.mul_comm]
  have pos : 0 < b^j := Nat.pow_pos (by omega)
  rw [split,total.blocks _ (b*b) (b^j),total.blocks _ (b*b) (b^j)]
  have lhs (i : Nat) (hi : i<b*b) :
      total (fun v => selectDigit b j a (i*b^j+v)*f ((i*b^j+v)%b^j)) (b^j) =
        if i=a then (↑(b*b:Nat):Int)*total f (b^j) else 0 := by
    have value (v : Nat) (hv : v<b^j) :
        tile b j (i*b^j+v)=i ∧ (i*b^j+v)%b^j=v := by
      have := Nat.mul_le_mul_right (b^j) hi
      rw [Nat.succ_mul] at this
      rw [tile,split,Nat.mod_eq_of_lt (by omega : i*b^j+v<b*b*b^j),Nat.mul_comm i,
        Nat.mul_add_div pos,Nat.div_eq_of_lt hv,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hv]
      exact ⟨rfl,rfl⟩
    have z : total (fun _ => (0:Int)) (b^j)=0 := by simp [total.const]
    split
    · rename_i eq
      rw [← total.mul]
      exact total.congr (fun v hv => by rw [selectDigit,(value v hv).1,(value v hv).2,if_pos eq])
    rename_i ne
    apply Eq.trans _ z
    exact total.congr (fun v hv => by rw [selectDigit,(value v hv).1,if_neg ne,Int.zero_mul])
  have rhs (i : Nat) (_ : i < b*b) : total (fun v => f ((i*b^j+v)%b^j)) (b^j) = total f (b^j) :=
    total.congr (fun v hv => by rw [Nat.mul_comm i,Nat.mul_add_mod,Nat.mod_eq_of_lt hv])
  rw [total.congr lhs,total.congr rhs,single,if_pos ha,total.const]

def bottom (b j : Nat) (xs : List Nat) := xs.map (·%b^j)

theorem conditional (hb : 2 ≤ b) (digits : ∀ i, pick i < b*b)
    (n j : Nat) (F : List Nat → Int) :
    cube (b^(j+2)) n (fun xs => pulse b j pick n xs*F (bottom b j xs)) =
    cube (b^(j+2)) n (fun xs => F (bottom b j xs)) := by
  induction n generalizing F with
  | zero => simp [cube,pulse]
  | succ n ih =>
    rw [cube,cube]
    let G := fun v => cube (b^(j+2)) n (fun xs => F (v::bottom b j xs))
    apply Eq.trans _ (pick_mean hb (digits n) j G)
    apply total.congr
    intro v _
    simp only [pulse,bottom,List.map_cons,Int.mul_assoc]
    rw [cube.mul]
    exact congrArg _ (ih (fun xs => F ((v%b^j)::xs)))

end Classification.General.PreNearby
