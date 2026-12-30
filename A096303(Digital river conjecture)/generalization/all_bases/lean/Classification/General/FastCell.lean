import Classification.General.JointRectangle

/-! Translation of the last strip of a square, the inner half of
FastPlacement §§2 and 4. All identities hold before any speed estimate. -/
namespace Classification.General

variable {b m e n X S Q Z T W N : Nat} {A : Int}

/-- A fixed prefix adds a constant to the drift throughout the cell. -/
structure FastCell (b e n S Q Z : Nat) (A : Int) (d : Nat) : Prop where
  side : S = b^n
  width : Q = b^(n-1)
  cost : (d : Int) = (S : Int) - ↑((b-1)*n) - A
  move : ∀ y, y < Q*S → step b e (Z+y) = Z+step b d y

theorem FreeSquare.last_cell (D : FreeSquare b e n X (A + ↑(b-1 : Nat)))
    (hb : 2 ≤ b) (hn : 0 < n) :
    ∃ Z d, X = Z+b^(n-1)*b^n ∧ FastCell b e n (b^n) (b^(n-1)) Z A d := by
  let R := b^(n-1)*b^n
  let Z := X-b^(n+n)+(b-1)*R
  have full : b^(n+n) = b*R := by
    unfold R
    rw [← Nat.pow_add, ← Nat.pow_succ', show (n-1+n).succ = n+n by omega]
  have eq : X = Z+R := by
    have cap := D.room
    unfold Z
    rw [Nat.sub_mul,Nat.one_mul, ← full]
    have : R ≤ b^(n+n) := by rw [full]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨d, hd, advance⟩ := D.drift
  refine ⟨Z, d+(b-1), eq, rfl, rfl, by omega, ?_⟩
  intro y hy
  change y < R at hy
  have inside : (b-1)*R+y < b^(n+n) := by
    rw [full, show b*R = (b-1)*R+R by rw [← Nat.succ_mul, show (b-1).succ=b by omega]]
    omega
  unfold Z
  rw [Nat.add_assoc, advance _ inside, Nat.add_assoc]
  have low : y < b^(n-1+n) := by rw [Nat.pow_add]; exact hy
  have pref := step_digit_prefix hb d (b-1) (n-1+n) y low
  rw [digits_small hb (b-1) (by omega), Nat.pow_add] at pref
  exact congrArg (X-b^(n+n)+·) pref

theorem FastCell.digit_cost {d : Nat} (cell : FastCell b e n S Q Z A d)
    (y : Nat) (hy : y < Q*S) :
    (digits b (Z+y) : Int)+e = (S : Int)-↑((b-1)*n)-A+digits b y := by
  have bound := cell.cost
  have move := cell.move y hy
  unfold step at move
  omega

theorem FastCell.phase {d : Nat} (cell : FastCell b e n S Q Z A d)
    (hb : 2 ≤ b) (hd : m ∣ b-1) : (Z+e)%m = d%m := by
  have p : 0 < Q*S := by
    rw [cell.width, cell.side]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have h := cell.move 0 p
  simp only [Nat.add_zero, step, digits_zero, Nat.zero_add] at h
  rw [show d = digits b Z+e by omega, ← Nat.mod_add_mod (digits b _),
    ← Nat.mod_mod_of_dvd (digits b _) hd, digits_mod hb, Nat.mod_mod_of_dvd _ hd,
    Nat.mod_add_mod]

theorem translate_term {e' x t D : Nat}
    (move : ∀ y, y < D → step b e (Z+y) = Z+step b e' y)
    (small : term b e' x t < D) :
    term b e (Z+x) t = Z+term b e' x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlo : term b e' x t < D := by rw [term,step] at small; omega
    rw [term,ih hlo,move _ hlo,term]

/-- The bounded positive-lead conclusion required of a fast comparison.
The number of local steps is fixed by the initial row and final lead. -/
def CellExit (b d Q S T W i x : Nat) : Prop :=
  ∃ u v t : Nat, InWindow T W u v ∧ u < Q ∧ v < S ∧ t+i+u = Q+1 ∧
    term b d (i*S+x) t = Q*S-u*S-1-v

namespace CellExit

variable {i x d : Nat}

theorem translate (exit : CellExit b d Q S T W i x)
    (cell : FastCell b e n S Q Z A d) (last : X = Z+Q*S) :
    ∃ u v t : Nat, InWindow T W u v ∧ u < Q ∧ v < S ∧ t+i+u = Q+1 ∧
      term b e (Z+(i*S+x)) t = X-u*S-1-v := by
  obtain ⟨u,v,t,win,hu,hv,time,h⟩ := exit
  have cap := Nat.mul_le_mul_right S (show u+1 ≤ Q from hu)
  rw [Nat.succ_mul] at cap
  have endPoint : term b d (i*S+x) t < Q*S := by omega
  refine ⟨u,v,t,win,hu,hv,time,?_⟩
  rw [translate_term cell.move endPoint,last,h]
  omega

end CellExit

/-- Equation (5) in a form that avoids truncated subtraction. -/
def InnerLanding (b e X Q T m N i y z : Nat) : Prop :=
  ∃ u k t : Nat, 1 ≤ u ∧ u ≤ T ∧ 1 ≤ k ∧ k ≤ m ∧
    t+i+u = Q+1+N+k ∧ term b e y t = X+z

theorem AllLabels.join_cell {i x i' x' d : Nat}
    (all : AllLabels b e (b^n) X T W N m (A + ↑(b-1 : Nat)))
    (hb : 2 ≤ b) (hd : m ∣ b-1) (hm : 0 < m)
    (sq : FreeSquare b e n X (A + ↑(b-1 : Nat)))
    (cell : FastCell b e n (b^n) Q Z A d) (last : X = Z+Q*b^n)
    (ex : CellExit b d Q (b^n) T W i x)
    (ex' : CellExit b d Q (b^n) T W i' x')
    (same : SameCycle m (Z+(i*b^n+x)+e) (Z+(i'*b^n+x')+e)) :
    ∃ z < b^n, InnerLanding b e X Q T m N i (Z+(i*b^n+x)) z ∧
      InnerLanding b e X Q T m N i' (Z+(i'*b^n+x')) z := by
  obtain ⟨M,τ,w,k,z,mem,bk,bridge⟩ := all
  obtain ⟨u,v,t,hwin,_,_,ht,hit⟩ := ex.translate cell last
  obtain ⟨u',v',t',hwin',_,_,ht',hit'⟩ := ex'.translate cell last
  obtain ⟨a,rfl,rfl⟩ := (mem _ _).mpr hwin
  obtain ⟨a',rfl,rfl⟩ := (mem _ _).mpr hwin'
  have phase := same.shift_terms hb hd t t'
  rw [hit,hit'] at phase
  have corr (l) := sq.entry hb hd hm (bridge.inputs l).1 (bridge.inputs l).2
  have join := bridge.merge a a'
    (((SameCycle.of_mod (corr a)).symm.trans phase).trans (SameCycle.of_mod (corr a')))
  refine ⟨z a,bridge.width a,⟨τ a,k a,t+(N+k a),hwin.1,hwin.2.1,
    (bk a).1,(bk a).2,by omega,?_⟩,
    ⟨τ a',k a',t'+(N+k a'),hwin'.1,hwin'.2.1,(bk a').1,(bk a').2,by omega,?_⟩⟩
  · rw [term_add,hit,bridge.actual]
  · rw [term_add,hit',bridge.actual,join]

end Classification.General
