import Classification.General.PreNextTags

/-! At the next price either every required phase has frequent
zero leads, or the signed table has one mark per tag. In the second
case two admissible signed launches at the same parameter already
agree at their common first-hit or deadline observation. -/
namespace Classification.General.PreNext
open PreTerminal (Mark)
open Matched PreTag

variable {R₀ : Nat}
variable {r : Obstruction.Row} {a T W N k i j : Nat} {p q : Int}
    {P : Mark → Prop} {c : Mark} {x y : Nat → Int}

theorem Stage.launch (s : Stage r.b a (Group r i) T W k)
    (hr : Tower r R₀) (present : Record r.b a (Group r i) k c)
    (zero : PreTag.Zero c) (target : stamp r.b a c=label r (j+1)) :
    ∃ lo x, PreTail.Launch r a j k lo x := by
  obtain ⟨_,x,t,⟨v,hv,rfl⟩,run,event⟩ := present
  obtain ⟨lead,miss⟩ := zero
  have endtime := event.clock
  rw [lead,Nat.add_zero] at endtime
  subst t
  have high := event.value
  rw [miss,Nat.add_zero,Nat.pow_succ',nat] at high
  have pos := Nat.pow_pos (n:=k) (by have := s.base; omega : 0 < r.b)
  have input : x 0 ≤ ↑(r.b^k:Nat) := by
    have u := pow_grows (by decide : 2 ≤ 2) k
    have le := Nat.mul_le_mul (by omega : k+1 ≤ 2^k) (by omega : k+1 ≤ 2^k)
    rw [← Nat.mul_pow] at le
    have := Nat.le_trans le (Nat.pow_le_pow_left (by have := s.base; omega : 2*2 ≤ r.b) k)
    have := run.high
    unfold entry at this
    omega
  refine ⟨0,x,Nat.zero_le _,input,?_,?_,?_,?_,?_⟩
  · intro t _ ht
    have := before event t ht
    rwa [Nat.pow_succ'] at this
  · intro t _ ht live
    rw [run.steps t ht,step,if_pos live]
  · intro t _ ht neg
    rw [run.steps t ht,step,if_neg (by omega),PreTail.allowance]
    omega
  · have := s.base
    have := Nat.le_mul_of_pos_left (r.b^k) (by omega : 0 < r.b)
    omega
  have atEnd := s.tag run ⟨v,hv,rfl⟩ event
  rw [roll_value] at atEnd
  have prior := run.steps.normal s.hb run.normal (by omega : r.b^k-1 ≤ r.b^k)
  rw [PreTail.phase_zero_of_cycle hr.toCycleData,PreTail.normal_iff.mp prior]
  change label r (r.b^k-1+v)=label r j
  apply cancel_tower (n:=1) hr
  rw [roll_label,roll_label,show 1+(r.b^k-1+v)=r.b^k+v by omega,Nat.add_comm 1 j]
  exact atEnd.symm.trans target

theorem Fixed.lastList (fixed : Fixed r.b a (Group r i) N P)
    (hr : Tower r R₀) (all : ∀ k ≥ N, Stage r.b a (Group r i) T W k)
    (full : Full r i a P) : Physical.Pre.LastList r i a := by
  intro p jp h
  obtain ⟨c,⟨pc,tag⟩,zero⟩ := full (p+1) jp.2
  exact ⟨h+N,by omega,(all (h+N) (by omega)).launch hr
    ((fixed.same _ (by omega) c).mp pc) zero tag⟩

structure Table (r : Obstruction.Row) (i a T W N : Nat) (P : Mark → Prop) : Prop where
  stages : ∀ k ≥ N, Stage r.b a (Group r i) T W k
  fixed : Fixed r.b a (Group r i) N P
  single : Single r.b a P

theorem table_of_tower (hr : Tower r R₀) (hb : 128 ≤ r.b) (i : Nat)
    (upper : PreInner.Coarse r.b a)
    (lower : ∃ N, ∀ n ≥ N, Lower r.b a (Group r i) n) :
    Physical.Pre.LastList r i a ∨ ∃ T W N P, Table r i a T W N P := by
  obtain ⟨T,W,h,all⟩ := stages_of_tower hr hb i upper lower
  have more : ∀ k ≥ h+R₀, Stage r.b a (Group r i) T W k := fun k hk => all k (by omega)
  obtain ⟨N,large,P,fixed⟩ := freeze more
  have later (k : Nat) (hk : N ≤ k) := all k (by omega)
  by_cases full : Full r i a P
  · exact Or.inl (fixed.lastList hr later full)
  exact Or.inr ⟨T,W,N,P,later,fixed,fixed.single (hr.later (by omega)) (more N large) full⟩

theorem table (hr : r ∈ Obstruction.rows) (hb : 128 ≤ r.b) (i : Nat)
    (upper : PreInner.Coarse r.b a)
    (lower : ∃ N, ∀ n ≥ N, Lower r.b a (Group r i) n) :
    Physical.Pre.LastList r i a ∨ ∃ T W N P, Table r i a T W N P :=
  table_of_tower (PreTag.checked hr) hb i upper lower

theorem Table.meet (data : Table r i a T W N P) (large : N ≤ k)
    (left : Launch r.b a k p x) (right : Launch r.b a k q y)
    (l : Group r i p) (u : Group r i q) (same : p%↑(r.b-1)=q%↑(r.b-1)) :
    ∃ t ≤ r.b^k, x t=y t ∧
      ∀ j < t, x j < ↑(r.b^(k+1):Nat) ∧ y j < ↑(r.b^(k+1):Nat) := by
  let B := r.b^(k+1)
  obtain ⟨t,c,_,one⟩ := PreTerminal.first (x:=nat x) (T:=r.b^k) (Y:=B) (D:=B)
    (Nat.zero_le _) (Nat.le_add_left _ _)
  obtain ⟨v,d,_,two⟩ := PreTerminal.first (x:=nat y) (T:=r.b^k) (Y:=B) (D:=B)
    (Nat.zero_le _) (Nat.le_add_left _ _)
  have pc := (data.fixed.same k large c).mpr ⟨p,x,t,l,left,one⟩
  have pd := (data.fixed.same k large d).mpr ⟨q,y,v,u,right,two⟩
  have s := data.stages k large
  have eq := data.single pc pd ((s.tag left l one).trans
    ((roll_congr same _).trans (s.tag right u two).symm))
  subst d
  have clock := one.clock
  have := two.clock
  have time : v=t := by omega
  subst v
  have := (s.details left l one).1
  have := (s.details right u two).1
  have low := one.value
  have high := two.value
  unfold nat at low high
  exact ⟨t,at_le one,by omega,fun j lt => ⟨before one j lt,before two j lt⟩⟩

end Classification.General.PreNext
