import Classification.OctalControl
namespace Classification.Octal.Speed
open Ascend

/-- Clock and position boundaries may differ. Both admit a suffix
    of m digits, with the two displayed digit budgets. -/
structure Pair (m c C B : Nat) : Prop where
  order : 2≤m
  clock : 8^m ∣ C
  position : 8^m ∣ B
  pos : 0<B
  pre : O.s (C-1)+1≤O.s (B-1)+c
  post : O.s C+7*m+7≤O.s (B-1)+c
  tiny : m=2 → O.s C+28≤O.s (B-1)+c

def Back (m c C B i x : Nat) :=
  ∃ j y, i<j ∧ j≤C+9 ∧ (m=2 → j≤C+1) ∧ B≤y ∧ Path c i x j y

variable {m c C B V S i j x r : Nat} {f : Nat → Nat}

theorem prefixDigits {n J u : Nat} (div : 8^n ∣ J) (lt : u<8^n) :
    O.s (J+u)=O.s J+O.s u := by
  obtain ⟨q,h⟩ := div
  have g : O.s (q*8^n+0)=O.s q+O.s 0 := O.prefixSum q n 0 (O.pow_pos _)
  rw [O.s_zero,Nat.add_zero,Nat.add_zero] at g
  rw [h,Nat.mul_comm _ q,g];exact O.prefixSum q n _ lt

theorem after (p : Pair m c C B) (s : Control m V S f) (le : r≤V) :
    Back m c C B C (B-1-r) := by
  have room := Nat.le_of_dvd p.pos p.position
  have size := s.room
  have order := p.order
  have big : 64≤8^m := O.pow_mono order
  by_cases tiny : m=2
  · have := s.two tiny
    have := p.tiny tiny
    have := s.digits r le
    have := leftDigits p.position p.pos (by omega : r<8^m)
    let y := B-1-r+O.s (B-1-r)+c-O.s C
    exact ⟨C+1,y,by omega,by omega,by omega,by unfold y;omega,
      .step (by unfold y;omega) (.refl _ _)⟩
  have := s.nine
  let gain := 7*m-S
  have dec : S+gain=7*m ∧ V<9*gain := by unfold gain;omega
  suffices run : ∀ n t v, t+n=9 → v≤V → v<n*gain →
      Back m c C B (C+t) (B-1-v) from run 9 0 r rfl le (by omega)
  intro n
  induction n with
  | zero => intro t v _ _ low;rw [Nat.zero_mul] at low;omega
  | succ n ih =>
    intro t v time low budget
    rw [Nat.succ_mul] at budget
    have := p.post
    have := s.digits v low
    have := leftDigits p.position p.pos (by omega : v<8^m)
    have := prefixDigits p.clock (by omega : t<8^m)
    have : O.s t≤7 := O.lowInclusive (u:=1) (by decide) (by change t≤8;omega)
    let y := B-1-v+O.s (B-1-v)+c-O.s (C+t)
    have e : y+O.s (C+t)=B-1-v+O.s (B-1-v)+c := by unfold y;omega
    by_cases done : B≤y
    · exact ⟨C+t+1,y,by omega,by omega,by omega,done,.step e (.refl _ _)⟩
    have drop : B-1-y+gain≤v := by omega
    obtain ⟨k,z,prog,lim,short,top,path⟩ :=
      ih (t+1) (B-1-y) (by omega) (by omega) (by omega)
    rw [show B-1-(B-1-y)=y by omega] at path
    exact ⟨k,z,by omega,lim,short,top,.step e path⟩

theorem before (p : Pair m c C B) (s : Control m V S f) (pos : 0<C)
    (time : i+j=C) (small : j≤8^m) (bound : r≤f j) :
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
    have := leftDigits p.position p.pos (by omega : r<8^m)
    have clk := leftDigits p.clock pos small
    rw [show C-1-j=i by omega] at clk
    let y := B-1-r+O.s (B-1-r)+c-O.s i
    have e : y+O.s i=B-1-r+O.s (B-1-r)+c := by unfold y;omega
    by_cases done : B≤y
    · exact ⟨i+1,y,by omega,by omega,by omega,done,.step e (.refl _ _)⟩
    obtain ⟨k,z,prog,lim,short,top,path⟩ :=
      ih (i:=i+1) (r:=B-1-y) (by omega) (by omega) (by omega)
    rw [show B-1-(B-1-y)=y by omega] at path
    exact ⟨k,z,by omega,lim,short,top,.step e path⟩

theorem returnPair (p : Pair m c C B) (time : i+1+j=C)
    (small : j<8^m) (high : B≤x) (digits : O.s (C-1)+2≤O.s x+c+7*m) :
    Back m c C B i x := by
  obtain ⟨V,S,f,s⟩ := control m p.order
  have := Nat.le_of_dvd p.pos p.position
  have := s.room
  have := s.cap.bound j (by omega)
  have := s.cap.fall j small
  have clk := leftDigits p.clock (by omega) small
  rw [show C-1-j=i by omega] at clk
  let y := x+O.s x+c-O.s i
  have e : y+O.s i=x+O.s x+c := by unfold y;omega
  by_cases done : B≤y
  · exact ⟨i+1,y,by omega,by omega,by omega,done,.step e (.refl _ _)⟩
  obtain ⟨k,z,prog,lim,short,top,path⟩ :=
    before p s (by omega) time (Nat.le_of_lt small) (r:=B-1-y) (by omega)
  rw [show B-1-(B-1-y)=y by omega] at path
  exact ⟨k,z,by omega,lim,short,top,.step e path⟩

end Classification.Octal.Speed
