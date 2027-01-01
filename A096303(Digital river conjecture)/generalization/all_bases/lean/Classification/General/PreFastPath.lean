import Classification.General.PreFastMeet

/-! The finite observations needed from an infinite ordinary
trajectory. A path is attached once it realizes the exact time
and state of one stabilized mark at a positive power. -/
namespace Classification.General.PreFast
open PreTerminal (Mark Seen)
open Matched

structure Path (b g : Nat) (p : Int) (lo : Nat) (x : Nat → Nat) : Prop where
  step : ∀ t, lo ≤ t → (x (t+1):Int)=Chart.positive b g t (x t)
  initial : Chart.Normal b g ⟨lo,x lo⟩ p

def Source (b g k : Nat) (p : Int) (lo : Nat) (x : Nat → Nat) : Prop :=
  1 ≤ lo ∧ lo ≤ 2 ∧ 3*b^k ≤ x lo ∧ x lo ≤ 4*b^k ∧ Path b g p lo x

def Attached (b N : Nat) (P : Mark → Prop) (lo : Nat) (x : Nat → Nat) : Prop :=
  ∃ k ≥ N, ∃ t ≥ lo, ∃ c, P c ∧ Seen b k 1 x t c

def Available (b g N : Nat) (P : Mark → Prop) (p : Int) : Prop :=
  ∃ M, ∀ k ≥ M, ∃ lo x, Source b g k p lo x ∧ Attached b N P lo x

/-- The reverse translation required of an outer program. -/
def Sends (b g : Nat) (allow : Int → Prop) (π : Int) (k v : Nat) : Prop :=
  ∀ {p : Int} {lo : Nat} {x : Nat → Nat}, allow p →
    PreTag.roll b (b^k) p=π%↑(b-1) → Source b g k p lo x →
    x (b^k+1)=b^(k+1)+v

/-- FixedFastTransfer (6)–(9), expressed using k=n-1 and
v=(b-1)k−A. The offset A is constant over the entire family. -/
def Families (b g : Nat) (allow : Int → Prop) : Prop :=
  ∃ H, ∀ V ≥ H, ∀ π, allow π → ∃ A : Nat, (b-1)*(4*V) ≤ A ∧
    (A:Int)%↑(b-1)=((g:Int)-2-2*π)%↑(b-1) ∧ ∀ k v, V ≤ v → v ≤ 4*V →
      (b-1)*k=A+v → Sends b g allow π k v

variable {b g N L U k lo hi t m j : Nat} {p q : Int} {x f : Nat → Nat} {P : Mark → Prop}

theorem Path.portion (run : Path b g p lo x) (l : lo ≤ t) : ExactPortion b g t hi x :=
  fun j h _ => run.step j (Nat.le_trans l h)

theorem Path.phase (run : Path b g p lo x) (hb : 2 ≤ b) (l : lo ≤ t) :
    PortionPhase b g t hi x p :=
  ((run.portion (Nat.le_refl _)).phase hb run.initial).restrict l (Nat.le_refl _)

theorem Path.congr (run : Path b g p lo x) (eq : p%↑(b-1)=q%↑(b-1)) :
    Path b g q lo x := ⟨run.step,run.initial.congr eq⟩

theorem Path.advance (run : Path b g p lo x) (hb : 2 ≤ b) (l : lo ≤ t) :
    Path b g p t x :=
  ⟨fun _ h => run.step _ (by omega),run.phase (hi:=t) hb l _ (Nat.le_refl _) (Nat.le_refl _)⟩

theorem Available.congr (inputs : Available b g N P p) (eq : p%↑(b-1)=q%↑(b-1)) :
    Available b g N P q := by
  obtain ⟨H,all⟩ := inputs
  refine ⟨H,?_⟩
  intro k hk
  obtain ⟨l,x,⟨pos,two,low,high,path⟩,ready⟩ := all k hk
  exact ⟨l,x,⟨pos,two,low,high,path.congr eq⟩,ready⟩

/-- Translate a link back to an earlier cell. Only the reference
inputs are required to lie below the top. The other path is already
ordinary, so equality at the previous step supplies its lower bound. -/
theorem Path.copy (run : Path b g p lo x) (hb : 2 ≤ b)
    (path : ExactPortion b g (m*b^k+t) hi f)
    (span : m*b^k+t ≤ hi) (stop : hi ≤ b^(k+1)) (live : lo ≤ t)
    (under : ∀ i, m*b^k+t ≤ i → i < hi → f i < b^(k+2))
    (init : f (m*b^k+t)=m*b^(k+1)+x t) :
    f hi=m*b^(k+1)+x (hi-m*b^k) := by
  induction hi with
  | zero =>
    have : m*b^k+t=0 := by omega
    rw [this] at init
    rwa [show 0-m*b^k=t by omega]
  | succ i ih =>
    by_cases eq : m*b^k+t=i+1
    · rw [eq] at init
      rwa [show i+1-m*b^k=t by omega]
    have left : m*b^k+t ≤ i := by omega
    have prev := ih (path.restrict (Nat.le_refl _) (by omega)) left
      (by omega) (fun u l r => under u l (by omega))
    have clock := PreTerminal.remove (q:=m) (k:=k) (t:=i) hb (by omega) (by omega)
    have digit := PreTerminal.remove (q:=m) (k:=k+1) (t:=f i) hb (by omega)
      (under _ left (by omega))
    rw [show f i-m*b^(k+1)=x (i-m*b^k) by omega] at digit
    have step := path i left (by omega)
    have action := run.step (i-m*b^k) (by omega)
    unfold Chart.positive at step action
    rw [show i+1-m*b^k=i-m*b^k+1 by omega]
    omega

end Classification.General.PreFast
