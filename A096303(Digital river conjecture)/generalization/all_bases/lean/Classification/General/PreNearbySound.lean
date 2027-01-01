import Classification.General.PreNearby
import Classification.General.PreNearbyBank

/-! The finite experiment is evaluated on the consecutive residues
of just one deterministic trajectory. Until a carry exits the low
digits it recovers the true signed distance to a second trajectory. -/
namespace Classification.General.PreNearby

def sample (b B : Nat) (A : Int) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, s, v => (v%B)::sample b B A n (s+1) (Chart.positive b A s v).toNat

variable {b e v w g s H x y : Nat} {A : Int}

theorem difference (hb : 2 ≤ b) (eq : x+g=y)
    (fit : x%b^e+g < b^e) :
    inc b g (x%b^e)=(y:Int)-x+digits b y-digits b x := by
  have left := split hb e x
  have right := digits_prefix hb (x/b^e) e _ fit
  rw [← Nat.add_assoc,Nat.mul_comm (x/b^e),Nat.div_add_mod,eq] at right
  rw [inc,left,right]
  omega

theorem oriented (hb : 2 ≤ b)
    (fit : (v%b^e+offset (b^e) ((w:Int)-v))%b^e+((w:Int)-v).natAbs < b^e) :
    turn b ((w:Int)-v) ((v%b^e+offset (b^e) ((w:Int)-v))%b^e) =
      (w:Int)-v+digits b w-digits b v := by
  by_cases neg : (w:Int)-v < 0
  · let d := ((w:Int)-v).natAbs
    have state : v=w+d := by unfold d; omega
    have size : d ≤ b^e := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_lt fit)
    have low : (v%b^e+offset (b^e) ((w:Int)-v))%b^e=w%b^e := by
      rw [offset,if_pos neg,Nat.mod_add_mod]
      change (v+(b^e-d))%b^e=w%b^e
      rw [state,Nat.add_assoc,Nat.add_sub_of_le size,Nat.add_mod_right]
    rw [low] at fit
    rw [turn,if_pos neg,low,difference hb state.symm fit]
    omega
  have low : (v%b^e+offset (b^e) ((w:Int)-v))%b^e=v%b^e := by
    rw [offset,if_neg neg,Nat.add_zero,Nat.mod_mod]
  rw [low] at fit
  rw [turn,if_neg neg,low]
  exact difference hb (by omega) fit

theorem next (hb : 2 ≤ b) (large : (H+1)*(A.natAbs+(s+(H+1))) ≤ v) :
    0 ≤ Chart.positive b A s v ∧
      H*(A.natAbs+(s+1+H)) ≤ (Chart.positive b A s v).toNat := by
  have neg : -A ≤ ↑A.natAbs := by simpa using Int.le_natAbs (a:=-A)
  have := digits_le_value hb s
  rw [Nat.succ_mul] at large
  rw [show s+1+H=s+(H+1) by omega,Chart.positive]
  omega

theorem prepend {t : Nat} {f : Nat → Nat}
    (seg : ExactPortion b A (s+1) t f)
    (step : (f (s+1):Int)=Chart.positive b A s v) :
    ExactPortion b A s t (fun j => if j=s then v else f j) := by
  intro i l u
  dsimp only
  rw [if_neg (by omega : i+1 ≠ s)]
  by_cases eq : i=s
  · subst i
    rwa [if_pos rfl]
  rw [if_neg eq]
  exact seg i (by omega) u

theorem sound (hb : 2 ≤ b)
    (left : H*(A.natAbs+(s+H)) ≤ v) (right : H*(A.natAbs+(s+H)) ≤ w)
    (ok : failed b (b^e) ((w:Int)-v) (sample b (b^e) A H s v) = 0) :
    Meet b A s H v w := by
  induction H generalizing s v w with
  | zero =>
    rw [sample,failed] at ok
    have same : w=v := by split at ok <;> omega
    exact ⟨s,fun _ => v,fun _ => w,Nat.le_refl _,Nat.le_refl _,rfl,rfl,
      fun _ _ _ => by omega,fun _ _ _ => by omega,same.symm⟩
  | succ H ih =>
    obtain ⟨lp,ln⟩ := next hb left
    obtain ⟨rp,rn⟩ := next hb right
    rw [sample,failed] at ok
    split at ok
    · rename_i size
      have eq := oriented hb size
      have step : ((Chart.positive b A s w).toNat:Int)-(Chart.positive b A s v).toNat =
          (w:Int)-v+digits b w-digits b v := by
        rw [Int.toNat_of_nonneg lp,Int.toNat_of_nonneg rp,Chart.positive,Chart.positive]
        omega
      rw [eq,← step] at ok
      obtain ⟨t,x,y,l,u,x0,y0,run,run',done⟩ := ih ln rn ok
      refine ⟨t,(fun j => if j=s then v else x j),(fun j => if j=s then w else y j),
        by omega,by omega,if_pos rfl,if_pos rfl,
        prepend (v:=v) run (by rw [x0,Int.toNat_of_nonneg lp]),
        prepend (v:=w) run' (by rw [y0,Int.toNat_of_nonneg rp]),?_⟩
      simp only [if_neg (by omega : t ≠ s),done]
    omega

end Classification.General.PreNearby
