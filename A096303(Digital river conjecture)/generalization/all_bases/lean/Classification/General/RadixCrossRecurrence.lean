import Classification.General.RadixCrossChild

/-! Cofinal polynomial-entry hits force a finite row of first and second digits. A uniform cutoff rules out every spurious child before choosing the parent. -/
namespace Classification.General.Radix
namespace Crossing
open Matched

variable {b k h j i m n t r u z w y F K H E L M R Q U W V N a d s p q l lo hi : Nat}
  {D A π : Int} {allow : Int → Prop} {x : Nat → Nat}

def Reaches (b W M : Nat) (A : Int) (allow : Int → Prop) :=
  ∃ E, ∀ H, ∃ k≥H, Nonempty (Trip b k W M E A allow)

theorem stabilize (b W M E : Nat) (A : Int) (allow : Int → Prop) :
    ∃ H, ∀ k≥H, Nonempty (Trip b k W M E A allow) → Reaches b W M A allow := by
  by_cases yes : Reaches b W M A allow
  · exact ⟨0,fun _ _ _ => yes⟩
  apply Classical.byContradiction;intro bad
  apply yes
  refine ⟨E,?_⟩
  intro H
  apply Classical.byContradiction;intro miss
  exact bad ⟨H,fun k le ok => False.elim (miss ⟨k,le,ok⟩)⟩

theorem uniform (b E : Nat) (A : Int) (allow : Int → Prop) :
    ∃ H, ∀ k≥H, ∀ i<b, ∀ j<b*b, ∀ m<b,
      Nonempty (Trip b k 0 m E (cellPrice b i j A) allow) →
        Reaches b 0 m (cellPrice b i j A) allow := by
  apply Timing.synchronize
  intro i _
  apply Timing.synchronize
  intro j _
  apply Timing.synchronize
  exact fun m _ => stabilize b 0 m E (cellPrice b i j A) allow

structure Profile (b W M : Nat) (A D : Int) (allow : Int → Prop) (f : Nat → Nat) : Prop where
  small : ∀ i, W≤i → i<b → f i<b*b
  early : ∀ i, W≤i → i<b → f i/b≤M
  price : ∀ i, W≤i → i<b → D≤cellPrice b i (f i) A
  order : ∀ i, W≤i → i+1<b → f i≤f (i+1)
  child : ∀ i, W≤i → i+1<b → f i/b=f (i+1)/b →
    Reaches b 0 (f (i+1)%b-f i%b) (cellPrice b i (f i) A) allow

theorem Reaches.profile (reaches : Reaches b W M A allow) (hb : 2≤b)
    (rotate : ∀ k, N≤k → Rotates (b^k) allow) (peak : LinearPeak b D K allow) :
    ∃ f, Profile b W M A D allow f := by
  obtain ⟨E,many⟩ := reaches
  obtain ⟨H,ok⟩ := uniform b (nextBudget b K E A) A allow
  obtain ⟨R,space⟩ := SiteTiming.cubic_small hb (nextBudget b K E A)
  obtain ⟨k,deep,⟨tr⟩⟩ := many (N+H+R+1)
  cases k with
  | zero => omega
  | succ k =>
    have big := space (k+1) (by omega)
    dsimp only at big
    rw [Nat.mul_succ] at big
    have room : nextBudget b K E A*(k+1)^3<b^(k+1) := by
      have := Nat.pow_pos (n:=k+1) (by omega : 0<b)
      by_cases eq : nextBudget b K E A=0
      · rw [eq,Nat.zero_mul];omega
      omega
    have rot := rotate k (by omega)
    let s := fun i (l : W≤i) (hi : i<b) => Classical.choice (tr.slice hb rot peak room l hi)
    let f := fun i => if h : W≤i ∧ i<b then (s i h.1 h.2).code else 0
    have eq (i : Nat) (l : W≤i) (h : i<b) : f i=(s i l h).code := dif_pos ⟨l,h⟩
    refine ⟨f,?_,?_,?_,?_,?_⟩
    · intro i l h;rw [eq i l h];exact Slice.bound _ hb
    · intro i l h;rw [eq i l h];exact Slice.early _ hb
    · intro i l h;rw [eq i l h];exact (s i l h).active
    · intro i l h
      rw [eq i l (by omega),eq (i+1) (by omega) h]
      exact Slice.order _ hb _
    intro i l h same
    apply ok k (by omega) i (by omega) (f i)
      (by rw [eq i l (by omega)];exact Slice.bound _ hb) _
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (by omega)))
    rw [eq i l (by omega),eq (i+1) (by omega) h] at same ⊢
    exact Slice.child _ hb rot (by omega) _ same
end Crossing

end Classification.General.Radix
