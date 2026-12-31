import Classification.General.UnitWindow
import Classification.General.UnitAdvance

/-! Apply the same short-clock test on the last stretch above a pivot,
splitting at each aligned boundary. The statement records the stronger
terminal estimate as well as the bound at every intermediate clock. -/
namespace Classification.General.UnitTurn
open Matched UnitPrice

variable {b n j V Y lo hi : Nat} {d p : Int} {x : Nat → Nat} {allow : Int → Prop}

def AtEnd (b n j V Y : Nat) (d : Int) (hi z : Nat) :=
  z < Y+b^n ∧ (b^j ∣ hi → z ≤ Y+V ∧
    (coefficient b d (hi-b^j) Y ≤ d-2*↑(b-1 : Nat) → z ≤ Y+cap b n))

def Paid (b j Y lo hi : Nat) (d : Int) :=
  ∀ T, b^j ∣ T → lo < T+b^j → T < hi → coefficient b d T Y ≤ d-1

theorem cap_mono (b n : Nat) : cap b n ≤ cap b (n+1) :=
  Nat.mul_le_mul_left _ (by omega : max 16 n ≤ max 16 (n+1))

theorem cap_fits (hb : 43 ≤ b) (hn : 7 ≤ n) : cap b (n+1) < b^n := by
  have le : max 16 (n+1) < b^(n-1) := by
    have aux (k : Nat) : k+18 < b^(k+1) := by
      induction k with
      | zero => simp; omega
      | succ k ih =>
        have := Nat.mul_le_mul_left (b^(k+1)) (by omega : 2 ≤ b)
        rw [Nat.pow_succ b (k+1)]
        omega
    have h := aux (n-2)
    rw [show n-2+1=n-1 by omega] at h
    omega
  have h := Nat.mul_lt_mul_of_pos_left le (by omega : 0 < b)
  rw [← Nat.pow_succ',show (n-1).succ = n by omega] at h
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) h

variable (s : Scale b d allow n j V)
include s

theorem Scale.stretch (space : b^n ∣ Y) (paid : Paid b j Y lo hi d)
    (seg : ExactPortion b d lo hi x) (ok : allow p) (phase : PortionPhase b d lo hi x p)
    (order : lo ≤ hi) (entry : x lo ≤ Y+cap b n)
    (above : ∀ t, lo ≤ t → t ≤ hi → Y ≤ x t)
    (under : ∀ t, lo ≤ t → t < hi → x t < Y+b^n) : AtEnd b n j V Y d hi (x hi) := by
  have hb := s.base
  have base : 2 ≤ b := by omega
  have size := Nat.lt_of_le_of_lt (cap_mono b n) (cap_fits hb s.deep)
  have rest := s.restart
  induction hi using Nat.strongRecOn with
  | ind hi ih =>
    by_cases eq : hi = lo
    · subst hi
      exact ⟨by omega,fun _ => ⟨by omega,fun _ => entry⟩⟩
    let T := b^j*((hi-1)/b^j)
    have div : b^j ∣ T := Nat.dvd_mul_right _ _
    have slice : T < hi ∧ hi ≤ T+b^j := by
      have pos : 0 < b^j := Nat.pow_pos (by omega)
      have full := Nat.mul_div_le (hi-1) (b^j)
      have whole := Nat.mod_add_div (hi-1) (b^j)
      have tiny := Nat.mod_lt (hi-1) pos
      unfold T
      omega
    let l := max lo T
    have start : T ≤ l := Nat.le_max_right _ _
    have live : lo ≤ l := Nat.le_max_left _ _
    have le : l ≤ hi := by unfold l; omega
    have init : x l ≤ Y+cap b n ∨ (l=T ∧ x l ≤ Y+V) := by
      by_cases early : T ≤ lo
      · exact .inl (by rwa [show l = lo from Nat.max_eq_left early])
      have prev := ih T slice.1 (fun u du lu tu => paid u du lu (by omega))
        (seg.restrict (Nat.le_refl _) (by omega)) (phase.restrict (Nat.le_refl _) (by omega))
        (by omega) (fun t lt ut => above t lt (by omega))
        (fun t lt ut => under t lt (by omega))
      have eq : l = T := Nat.max_eq_right (by omega)
      exact .inr ⟨eq,by rw [eq]; exact (prev.2 div).1⟩
    have path := (seg.restrict live (Nat.le_refl _)).shift_prefixes base div space start
      slice.2 (fun t lt ut => above t (by omega) ut) (fun t lt ut => under t (by omega) ut)
    have norm := normal_drop base start (above _ live le) (phase _ live le)
    have test := s.window (paid _ div (by omega) slice.1) (by omega : l-T ≤ hi-T)
      (by omega) (x:=drop T Y x) (by rw [drop_eval _ _ start]; omega)
      path (s.rot T div p ok) (path.phase base norm)
    rw [drop_eval _ _ (Nat.le_of_lt slice.1)] at test
    refine ⟨by omega,?_⟩
    intro align
    have length : hi-T = b^j := by
      have := Nat.le_of_dvd (by omega : 0 < hi-T) (Nat.dvd_sub align div)
      omega
    obtain ⟨first,last⟩ := test.2 length
    rw [show hi-b^j=T by omega]
    exact ⟨by omega,fun c => by have := last c; omega⟩

theorem Scale.across (space : b^n ∣ Y) (paid : Paid b j Y lo hi d)
    (seg : ExactPortion b d lo hi x) (ok : allow p) (phase : PortionPhase b d lo hi x p)
    (order : lo ≤ hi) (entry : x lo ≤ Y+cap b n)
    (fresh : ∀ t, lo ≤ t → t < hi → x t < Y → x (t+1) ≤ Y+cap b n) :
    AtEnd b n j V Y d hi (x hi) := by
  have all (t : Nat) (l : lo ≤ t) (u : t ≤ hi) : AtEnd b n j V Y d t (x t) := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases hit : Y ≤ x t
      · obtain ⟨i,li,ui,init,above⟩ := last_entry l entry
          (fun z lz uz => fresh z lz (by omega)) hit
        exact s.stretch space (fun T div lt ut => paid _ div (by omega) (by omega))
          (seg.restrict li u) ok (phase.restrict li u) ui init above
          (fun z lz uz => (ih z uz (by omega) (by omega)).1)
      exact ⟨by omega,fun _ => ⟨by omega,fun _ => by omega⟩⟩
  exact all hi order (Nat.le_refl _)

end Classification.General.UnitTurn
