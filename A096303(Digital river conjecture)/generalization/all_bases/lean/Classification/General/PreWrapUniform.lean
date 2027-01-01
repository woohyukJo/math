import Classification.General.PreWrapBound
import Classification.General.PreShortPrice

/-! One common onset covers every combination of leading digits and both rational weights. No choice of a witness path enters this onset. -/
namespace Classification.General.PreFast.Sync.Grid
open Mass Matched LinePortion LinePrice DigitBand PreDelay
variable {b k j u v d i w a h g K q t l x y : Nat} {allow : Int → Prop} {A p : Int} {z : Weight}

theorem uniform {P : Nat → Nat → Prop} (B : Nat)
    (one : ∀ i≤B, ∃ N, ∀ k≥N, P k i) : ∃ N, ∀ k≥N, ∀ i≤B, P k i := by
  induction B with
  | zero =>
    obtain ⟨N,h⟩ := one 0 (Nat.le_refl _)
    exact ⟨N,fun k l i eq => by rw [show i=0 by omega];exact h k l⟩
  | succ b ih =>
    obtain ⟨N,prior⟩ := ih (fun i l => one i (by omega))
    obtain ⟨M,last⟩ := one (b+1) (Nat.le_refl _)
    refine ⟨N+M,?_⟩
    intro k hk i hi
    by_cases eq : i=b+1
    · subst i;exact last k (by omega)
    exact prior k (by omega) i (by omega)

def Bounds (b k g : Nat) (allow : Int → Prop) :=
  ∀ {u v x y q : Nat} {s : Bool}, q≤b → Valid b q u v x y s →
    Barrier b k g q u v x y allow

theorem Base.all (r : Base b g allow) : ∃ N, ∀ k≥N, Bounds b k g allow := by
  have cal := (PreShort.costs r.hb r.top).2.2.1
  have all : ∃ N, ∀ k≥N, ∀ q≤b, ∀ u≤b, ∀ v≤b, ∀ x≤b, ∀ y≤b, ∀ s,
      Valid b q u v x y s → Barrier b k g q u v x y allow := by
    apply uniform;intro q _
    apply uniform;intro u _
    apply uniform;intro v _
    apply uniform;intro x _
    apply uniform;intro y _
    by_cases ok : ∃ s, Valid b q u v x y s
    · obtain ⟨s,h⟩ := ok
      obtain ⟨N,get⟩ := r.bound cal h
      exact ⟨N,fun k hk _ _ => get k hk⟩
    exact ⟨0,fun _ _ s h => (ok ⟨s,h⟩).elim⟩
  obtain ⟨N,get⟩ := all
  refine ⟨N,?_⟩
  intro k hk u v x y q s fee test
  have := test.1
  have := test.2.1
  have := test.2.2.1
  have := test.2.2.2.1
  intro l t f p
  exact get k hk q fee u (by omega) v (by omega) x (by omega) y (by omega) s test (l:=l) (t:=t) (f:=f) (p:=p)

theorem segment (hz : z.Valid) (left : u≤v) (high : v≤b) :
    before z b v-before z b u≤before z b (v-u) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le left
  rw [Nat.add_sub_cancel_left]
  induction m with
  | zero => simp
  | succ m ih =>
    have := ih (by omega) (by omega)
    rw [← Nat.add_assoc,before_succ hz (by omega : u+m<b),before_succ hz (by omega : m<b)]
    have : digit z b (u+m)≤digit z b m :=
      scaled_antitone hz (by omega) (by omega)
    omega

theorem Valid.cheaper {s : Bool} {n : Nat} (hb : 128≤b)
    (pass : Valid b q u v x y s) (le : n≤q) : Valid b n u v x y s := by
  obtain ⟨l,r,init,fit,gap⟩ := pass
  have hz := PreDelay.valid hb s
  refine ⟨l,r,init,fit,?_⟩
  unfold Test at gap ⊢
  obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le le
  rw [eq,Nat.pow_add (wt b s).q,Nat.pow_add (wt b s).n,
    Nat.mul_right_comm _ ((wt b s).q^t),Nat.mul_right_comm _ ((wt b s).q^t),
    Nat.mul_right_comm _ ((wt b s).n^t),Nat.mul_right_comm _ ((wt b s).n^t)] at gap
  apply Nat.lt_of_mul_lt_mul_right
  exact Nat.lt_of_lt_of_le gap (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt hz.2) _))

theorem Valid.sub {s : Bool} {j n : Nat} (hb : 128≤b)
    (pass : Valid b q 0 v x y s)
    (l : i<j) (r : j≤b) (short : j≤i+v) (le : n≤q) :
    Valid b n i j x y s := by
  obtain ⟨_,top,init,fit,gap⟩ := pass.cheaper hb le
  have hz := PreDelay.valid hb s
  have small := Nat.le_trans (segment hz (Nat.le_of_lt l) r)
    (before_mono hz (by omega : j-i≤v) top)
  unfold Test at gap
  rw [before_zero,Nat.sub_zero] at gap
  refine ⟨l,r,init,fit,?_⟩
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ small)
  exact gap

end Classification.General.PreFast.Sync.Grid
