import Classification.Decimal.Gate.Control
import Classification.Decimal.Gate.Catch
namespace Classification.Decimal.Speed
open Ascend

/-- Clock and position boundaries may differ. Both admit a suffix
    of m digits, with the two displayed digit budgets. -/
structure Pair (m c C B : Nat) : Prop where
  order : 2≤m
  clock : 10^m ∣ C
  position : 10^m ∣ B
  pos : 0<B
  pre : D.s (C-1)+2≤D.s (B-1)+c
  post : D.s C+9*m+9≤D.s (B-1)+c
  tiny : m=2 → D.s C+36≤D.s (B-1)+c

def Back (m c C B i x : Nat) :=
  ∃ j y, i<j ∧ j≤C+11 ∧ (m=2 → j≤C+1) ∧ B≤y ∧ Path c i x j y

variable {m c C B V S i j x r : Nat} {f : Nat → Nat}

theorem after (p : Pair m c C B) (s : Control m V S f) (le : r≤V) :
    Back m c C B C (B-1-r) := by
  have room := Nat.le_of_dvd p.pos p.position
  have size := s.room
  have order := p.order
  have big : 100≤10^m := D.pow_mono order
  by_cases tiny : m=2
  · have := s.two tiny
    have := p.tiny tiny
    have := s.digits r le
    have := leftDigits p.position p.pos (by omega : r<10^m)
    let y := B-1-r+D.s (B-1-r)+c-D.s C
    exact ⟨C+1,y,by omega,by omega,by omega,by unfold y;omega,
      .step (by unfold y;omega) (.refl _ _)⟩
  have := s.eleven
  let gain := 9*m-S
  have dec : S+gain=9*m ∧ V<11*gain := by unfold gain;omega
  suffices run : ∀ n t v, t+n=11 → v≤V → v<n*gain →
      Back m c C B (C+t) (B-1-v) from run 11 0 r rfl le (by omega)
  intro n
  induction n with
  | zero => intro t v _ _ low;rw [Nat.zero_mul] at low;omega
  | succ n ih =>
    intro t v time low budget
    rw [Nat.succ_mul] at budget
    have := p.post
    have := s.digits v low
    have := leftDigits p.position p.pos (by omega : v<10^m)
    have := prefixDigits p.clock (by omega : t<10^m)
    have : D.s t≤9 := D.lowInclusive (u:=1) (by decide) (by change t≤10;omega)
    let y := B-1-v+D.s (B-1-v)+c-D.s (C+t)
    have e : y+D.s (C+t)=B-1-v+D.s (B-1-v)+c := by unfold y;omega
    by_cases done : B≤y
    · exact ⟨C+t+1,y,by omega,by omega,by omega,done,.step e (.refl _ _)⟩
    have drop : B-1-y+gain≤v := by omega
    obtain ⟨k,z,prog,lim,short,top,path⟩ :=
      ih (t+1) (B-1-y) (by omega) (by omega) (by omega)
    rw [show B-1-(B-1-y)=y by omega] at path
    exact ⟨k,z,by omega,lim,short,top,.step e path⟩

theorem before (p : Pair m c C B) (s : Control m V S f) (pos : 0<C)
    (time : i+j=C) (small : j≤10^m) (bound : r≤f j) :
    Back m c C B i (B-1-r) := by
  have room := Nat.le_of_dvd p.pos p.position
  have size := s.room
  induction j generalizing i r with
  | zero =>
    rw [Nat.add_zero] at time
    subst i
    exact after p s (Nat.le_trans bound (s.cap.bound _ small))
  | succ j ih =>
    have := s.cap.bound _ small
    have := s.cap.bound j (by omega)
    have := s.cap.stay j small r bound
    have := p.pre
    have := leftDigits p.position p.pos (by omega : r<10^m)
    have clk := leftDigits p.clock pos small
    rw [show C-1-j=i by omega] at clk
    let y := B-1-r+D.s (B-1-r)+c-D.s i
    have e : y+D.s i=B-1-r+D.s (B-1-r)+c := by unfold y;omega
    by_cases done : B≤y
    · exact ⟨i+1,y,by omega,by omega,by omega,done,.step e (.refl _ _)⟩
    obtain ⟨k,z,prog,lim,short,top,path⟩ :=
      ih (i:=i+1) (r:=B-1-y) (by omega) (by omega) (by omega)
    rw [show B-1-(B-1-y)=y by omega] at path
    exact ⟨k,z,by omega,lim,short,top,.step e path⟩

theorem returnPair (p : Pair m c C B) (time : i+1+j=C)
    (small : j<10^m) (high : B≤x) (digits : D.s (C-1)+3≤D.s x+c+9*m) :
    Back m c C B i x := by
  obtain ⟨V,S,f,s⟩ := control m p.order
  have := Nat.le_of_dvd p.pos p.position
  have := s.room
  have := s.cap.bound j (by omega)
  have := s.cap.fall j small
  have clk := leftDigits p.clock (by omega) small
  rw [show C-1-j=i by omega] at clk
  let y := x+D.s x+c-D.s i
  have e : y+D.s i=x+D.s x+c := by unfold y;omega
  by_cases done : B≤y
  · exact ⟨i+1,y,by omega,by omega,by omega,done,.step e (.refl _ _)⟩
  obtain ⟨k,z,prog,lim,short,top,path⟩ :=
    before p s (by omega) time (Nat.le_of_lt small) (r:=B-1-y) (by omega)
  rw [show B-1-(B-1-y)=y by omega] at path
  exact ⟨k,z,by omega,lim,short,top,.step e path⟩

end Classification.Decimal.Speed
