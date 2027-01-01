import Classification.General.CenterLocal

/-! Extract a safety condition from a successful inverse scan at any
intermediate clock. Indices count backwards from the exit clock. -/
namespace Classification.General.Center

variable {p k n : Nat} {J : Job} {i x y : Int}

def beginAt (b k : Nat) : Int := if k=16 then 0 else -↑(U b)

def frame (J : Job) (p k : Nat) : Nat → List Box
  | 0 => initial J p
  | n+1 => pull J p k (↑(V J.b)-↑(n+1 : Nat)) (frame J p k n)

def table (J : Job) (p k : Nat) (i : Int) := frame J p k (↑(V J.b)-i).toNat

def Safe (J : Job) (p k : Nat) (i x : Int) :=
  -4*↑(Q J.b) ≤ x ∧ ¬ holds (table J p k i) x

theorem splitQ (b : Nat) : U b + V b = Q b := by unfold U V; omega

theorem initial_run (pass : check J p k = true) :
    run J p k (beginAt J.b k) (↑(V J.b)-beginAt J.b k).toNat (initial J p) = true := by
  unfold check at pass
  unfold beginAt
  split at pass
  · rename_i eq
    rw [if_pos eq,Int.sub_zero,Int.toNat_ofNat]; exact pass
  rename_i ne
  rw [if_neg ne,show (↑(V J.b)- -↑(U J.b) : Int).toNat = Q J.b by
    have := splitQ J.b; omega]
  exact pass

theorem sweep (pass : check J p k = true) (lo : beginAt J.b k ≤ i) (hi : i ≤ V J.b) :
    run J p k (beginAt J.b k) (i-beginAt J.b k).toNat (table J p k i) = true := by
  unfold table
  generalize eq : (↑(V J.b)-i).toNat = n
  induction n generalizing i with
  | zero =>
    have : i = ↑(V J.b) := by omega
    subst i
    exact initial_run pass
  | succ n ih =>
    have prev := ih (i:=i+1) (by omega) (by omega) (by omega)
    rw [show (i+1-beginAt J.b k).toNat=(i-beginAt J.b k).toNat+1 by omega,run] at prev
    split at prev
    · rw [frame,show (↑(V J.b)-↑(n+1 : Nat) : Int)=i by omega]
      rwa [show beginAt J.b k+↑(i-beginAt J.b k).toNat=i by omega] at prev
    exact (Bool.false_ne_true prev).elim

theorem guarded (pass : check J p k = true) (lo : beginAt J.b k ≤ i) (hi : i ≤ V J.b) :
    guard J.b k i (table J p k i) = true := by
  have prev := sweep pass lo hi
  generalize eq : (i-beginAt J.b k).toNat = n at prev
  cases n with
  | zero =>
    have equal : beginAt J.b k = i := by omega
    rw [run,Bool.and_eq_true] at prev
    exact equal ▸ prev.1
  | succ n =>
    rw [run] at prev
    split at prev
    · rename_i ok
      rwa [show beginAt J.b k+↑(n+1 : Nat)=i by omega] at ok
    exact (Bool.false_ne_true prev).elim

theorem unsafe_bound (pass : check J p k = true) (lo : beginAt J.b k ≤ i) (hi : i ≤ V J.b)
    (bad : holds (table J p k i) x) :
    x ≤ ↑(Q J.b)-17*↑(J.b-1 : Nat) ∧ x-i ≤ ↑(Q J.b)-J.b-1 ∧
    (k=16 → i ≤ J.b → x < 0) := by
  obtain ⟨v,mem,l,u⟩ := bad
  have h := of_decide_eq_true (List.all_eq_true.mp (guarded pass lo hi) v mem)
  split at h
  · omega
  omega

theorem above_safe (hb : 11 ≤ J.b) (pass : check J p k = true)
    (lo : beginAt J.b k ≤ i) (hi : i ≤ V J.b) (above : ↑(Q J.b) ≤ x) :
    Safe J p k i x := by
  refine ⟨by omega,fun bad => ?_⟩
  have := (unsafe_bound pass lo hi bad).1
  omega

theorem high_safe (pass : check J p 16 = true)
    (lo : 0 ≤ i) (hi : i ≤ V J.b) (early : i ≤ J.b) (entry : 0 ≤ x) :
    Safe J p 16 i x := by
  refine ⟨by omega,fun bad => ?_⟩
  have := (unsafe_bound pass (by simpa [beginAt] using lo) hi bad).2.2 rfl early
  omega

theorem enter_safe (pass : check J p k = true) (full : k ≠ 16)
    (bound : -↑(U J.b) < J.offset p) (entry : -↑(U J.b)+J.offset p ≤ x) :
    Safe J p k (-↑(U J.b)) x := by
  have split := splitQ J.b
  have ok := sweep pass (i:=-↑(U J.b)) (by simp [beginAt,full]) (by omega)
  rw [beginAt,if_neg full,Int.sub_self,Int.toNat_zero,run,Bool.and_eq_true] at ok
  have all := (Bool.or_eq_true_iff.mp ok.2).resolve_left
    (fun eq => full (beq_iff_eq.mp eq))
  refine ⟨by omega,?_⟩
  rintro ⟨v,mem,_,hi⟩
  have := of_decide_eq_true (List.all_eq_true.mp all v mem)
  omega

theorem exit_safe (hb : 2 ≤ J.b) (safe : Safe J p k (V J.b) x)
    (eq : x % ↑(J.b-1) = J.res p (V J.b)) :
    ↑(V J.b) + J.offset (p+Q J.b) ≤ x := by
  obtain ⟨l,good⟩ := safe
  apply Int.le_of_not_gt
  intro fail
  apply good
  rw [table,Int.sub_self,Int.toNat_zero,frame]
  exact ⟨_,List.mem_cons_self,l,floor_le hb (by omega) eq⟩

theorem next_table (before : i < V J.b) :
    table J p k i = pull J p k i (table J p k (i+1)) := by
  unfold table
  rw [show ((V J.b:Int)-i).toNat=((V J.b:Int)-(i+1)).toNat+1 by omega,frame]
  rw [show (↑(V J.b)-↑(((V J.b:Int)-(i+1)).toNat+1 : Nat) : Int)=i by omega]

theorem Safe.lower (safe : Safe J p k i x) (before : i < V J.b) : -↑(Q J.b) ≤ x := by
  apply Int.le_of_not_gt
  intro small
  exact safe.2 (by rw [next_table before]; exact sentinel safe.1 small)

theorem Safe.step (safe : Safe J p k i x) (hb : 11 ≤ J.b) (price : -↑J.b ≤ J.a)
    (lower : 3 ≤ k) (upper : k ≤ 16) (clock : -↑(Q J.b) ≤ i) (before : i < V J.b)
    (top : x < Q J.b) (same : x%↑(J.b-1)=J.res p i) (rule : Step J.b k J.a i x y) :
    Safe J p k (i+1) y := by
  have low := safe.lower before
  have := splitQ J.b
  refine ⟨step_lower hb price lower upper low top clock (by omega) rule,?_⟩
  intro bad
  apply safe.2
  rw [next_table before]
  exact covers (by omega) low top same rule bad

end Classification.General.Center
