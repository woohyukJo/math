import Classification.General.PreFastPath

/-! From an attached state reach arbitrarily high powers, then
descend to the requested cut by the one-cell delay estimate. -/
namespace Classification.General.PreFast
open PreTerminal (Mark Seen)
open Physical.Pre (FastRecords)
open Matched

variable {r : Obstruction.Row} {D : Requests.Data} {g i N L U k h lo t j q : Nat}
    {p : Int} {x : Nat → Nat} {P : Mark → Prop} {c : Mark}

def At (b k : Nat) (P : Mark → Prop) (lo : Nat) (x : Nat → Nat) (q : Nat) :=
  ∃ t ≥ lo, ∃ c, P c ∧ Seen b k q x t c

variable (data : FastRecords r D i g L U N P)
include data

theorem move (run : Path r.b g p lo x) (large : N ≤ k) (lt : q < r.b)
    (seen : At r.b k P lo x q) : At r.b k P lo x (q+1) := by
  obtain ⟨t,live,c,pc,time,val⟩ := seen
  obtain ⟨y,py,u,v,f,clock,state,path,e⟩ := (data.fixed.turn k large).next _ pc
  let m := r.b-1-q
  have split (w : Nat) : (r.b-1)*w=m*w+q*w := by
    rw [← Nat.add_mul,show m+q=r.b-1 by unfold m; omega]
  have total (w : Nat) : r.b*w=m*w+(q+1)*w := by
    rw [← Nat.add_mul,show m+(q+1)=r.b by unfold m; omega]
  rw [split] at clock state
  have : u=m*r.b^k+t := by omega
  subst u
  have endtime := e.clock
  have copy := run.copy (data.stage k large).hb path e.ord
    (by rw [Nat.pow_succ']; omega) live
    (fun s l r => by rw [Nat.pow_succ' (n:=k+1)]; exact e.below s l r) (by omega)
  have out := e.value
  rw [total] at endtime out
  have := e.ord
  exact ⟨v-m*r.b^k,by omega,y,py,by omega,by omega⟩

theorem climb (run : Path r.b g p lo x) (large : N ≤ k)
    (first : At r.b k P lo x 1) (later : k ≤ h) : At r.b h P lo x 1 := by
  obtain ⟨n,rfl⟩ := Nat.le.dest later
  clear later
  induction n with
  | zero => exact first
  | succ n ih =>
    have cells (j : Nat) (l : 1 ≤ j) (u : j ≤ r.b) : At r.b (k+n) P lo x j := by
      induction j with
      | zero => omega
      | succ j prev =>
        by_cases eq : j=0
        · subst j; exact ih
        exact move data run (by omega) (by omega) (prev (by omega) (by omega))
    have := (data.stage k large).hb
    obtain ⟨t,live,c,pc,clock,val⟩ := cells r.b (by omega) (Nat.le_refl _)
    rw [← Nat.pow_succ' (n:=k+n)] at clock
    rw [← Nat.pow_succ' (n:=k+n+1)] at val
    exact ⟨t,live,c,pc,by rw [Nat.one_mul]; exact clock,by rw [Nat.one_mul]; exact val⟩

theorem down (run : Path r.b g p lo x) (ok : Group r i p) (large : N ≤ k)
    (live : lo ≤ r.b^k) (pos : 1 ≤ q) (lt : q < r.b)
    (high : (q+1)*r.b^(k+1) ≤ x ((q+1)*r.b^k)+PreTerminal.gap r.b U (k+2)) :
    q*r.b^(k+1) ≤ x (q*r.b^k)+PreTerminal.gap r.b U k := by
  apply Nat.le_of_not_gt
  intro low
  have s := data.stage k large
  have := s.large
  have := s.base
  have := s.small
  have left := Nat.le_trans live (Nat.le_mul_of_pos_left (r.b^k) pos)
  have span : q*r.b^k ≤ (q+1)*r.b^k := by rw [Nat.succ_mul]; omega
  have stop : (q+1)*r.b^k ≤ r.b^(k+1) := by
    rw [Nat.pow_succ']; exact Nat.mul_le_mul_right _ lt
  have cost : 3*r.b*r.b^(k-1+1)=3*r.b^(k+1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k),Nat.pow_succ',Nat.mul_assoc]
  have limit : 10*(q*r.b^(k+1))+3*r.b*r.b^(k-1+1)<10*r.b^(k+2) := by
    have := Nat.mul_le_mul_right (r.b^(k+1)) (by omega : q+1 ≤ r.b)
    rw [Nat.succ_mul] at this
    rw [Nat.pow_succ' (n:=k+1)]
    omega
  have bound := s.deficit (run.portion left) ok (run.phase s.hb left) span span stop
    (by rw [Nat.succ_mul,Nat.sub_add_cancel (by omega : 1 ≤ k)]; omega)
    limit (by rw [Nat.max_self]; exact low)
  rw [Nat.succ_mul q (r.b^(k+1))] at high
  omega

theorem across (run : Path r.b g p lo x) (ok : Group r i p) (large : N ≤ k)
    (live : lo ≤ r.b^k) (pos : 1 ≤ q) (lt : q ≤ j) (top : j ≤ r.b)
    (high : j*r.b^(k+1) ≤ x (j*r.b^k)+PreTerminal.gap r.b U k) :
    q*r.b^(k+1) ≤ x (q*r.b^k)+PreTerminal.gap r.b U k := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : q=j+1
    · rwa [eq]
    have := PreTerminal.gap_mono r.b U (by omega : k ≤ k+2)
    exact ih (by omega) (by omega) (down data run ok large live (by omega) (by omega) (by omega))

theorem near (run : Path r.b g p lo x) (ok : Group r i p) (large : N ≤ h)
    (live : lo ≤ r.b^h) (pos : 1 ≤ q) (lt : q < r.b)
    (attached : Attached r.b N P lo x) :
    q*r.b^(h+1) ≤ x (q*r.b^h)+PreTerminal.gap r.b U h := by
  obtain ⟨k,hk,init⟩ := attached
  have hb := (data.stage h large).base
  have bp : 0 < r.b := by omega
  let m := k+h+2
  obtain ⟨t,l,c,pc,time,val⟩ := climb data run hk init (by unfold m; omega : k ≤ m+1)
  rw [Nat.one_mul] at time val
  have s := data.stage m (by unfold m; omega)
  have lead := data.fixed.lead pc
  have less := Nat.pow_le_pow_right bp (by unfold m; omega : N ≤ m)
  have first : (r.b-1)*r.b^m ≤ t := by
    rw [Nat.pow_succ'] at time
    rw [Nat.sub_mul,Nat.one_mul]
    omega
  have stop : t ≤ r.b^(m+1) := by omega
  have low : lo ≤ r.b^m := Nat.le_trans live
    (Nat.pow_le_pow_right bp (by unfold m; omega))
  have beginAt := Nat.le_trans low (Nat.le_mul_of_pos_left (r.b^m) (by omega : 0 < r.b-1))
  have tight := data.fixed.tight (m+1) (by unfold m; omega) c pc
  unfold PreTerminal.Tight at tight
  have extra := PreTerminal.gap_mono r.b U (by omega : m+1 ≤ m+2)
  change x t + c.miss=r.b^(m+2)+c.gain at val
  have prev := s.penultimate (run.portion (Nat.le_refl _)) ok (run.phase s.hb (Nat.le_refl _))
    l first stop (by omega)
  rw [Nat.max_eq_right beginAt] at prev
  have one := across data run ok (by unfold m; omega) low (Nat.le_refl 1)
    (by omega) (by omega) prev
  rw [Nat.one_mul,Nat.one_mul] at one
  suffices back : ∀ n, h < n → r.b^(n+1) ≤ x (r.b^n)+PreTerminal.gap r.b U n →
      q*r.b^(h+1) ≤ x (q*r.b^h)+PreTerminal.gap r.b U h from
    back m (by unfold m; omega) one
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro next high
    have active := Nat.le_trans live (Nat.pow_le_pow_right bp (by omega : h ≤ n))
    have last : r.b*r.b^(n+1) ≤ x (r.b*r.b^n)+PreTerminal.gap r.b U (n+2) := by
      rw [← Nat.pow_succ' (n:=n),← Nat.pow_succ' (n:=n+1)]
      exact Nat.le_trans high (Nat.add_le_add_left
        (PreTerminal.gap_mono r.b U (by omega : n+1 ≤ n+2)) _)
    have pen := down data run ok (by omega) active (by omega : 1 ≤ r.b-1)
      (by omega) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ r.b)])
    by_cases stopHere : h=n
    · subst n
      exact across data run ok large active pos (by omega) (by omega) pen
    have prior := across data run ok (by omega) active (Nat.le_refl 1) (by omega) (by omega) pen
    rw [Nat.one_mul,Nat.one_mul] at prior
    exact ih (by omega) prior

end Classification.General.PreFast
