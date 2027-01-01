import Classification.General.PreMissDescent
import Classification.General.PreTag

/-! An ordinary nonnegative path and the final cell of a witnessed
miss have the same translated updates. This also works on the first
cell once the inputs have been matched at clock one. -/
namespace Classification.General.PreMiss
open PreTerminal PreTag

variable {b k L U N a q m t : Nat} {p : Int} {x f : Nat → Nat}
    {allow : Int → Prop} {P : Mark → Prop} {c : Mark}

def Aligned (b k : Nat) (P : Mark → Prop) (x : Nat → Nat) (q : Nat) :=
  ∃ c, P c ∧ x (q*b^k)+c.miss=q*b^(k+1)

theorem finish (hb : 2 ≤ b) (run : Run b a x p)
    (path : ExactPortion b a (T b k) (b*b^k) f)
    (below : ∀ s, T b k ≤ s → s < b*b^k → f s < b*b^(k+1))
    (split : m+q=b-1) (time : t ≤ b^k)
    (init : f (T b k+t)=m*b^(k+1)+x (q*b^k+t)) :
    f (b*b^k)=m*b^(k+1)+x ((q+1)*b^k) := by
  have add : T b k=m*b^k+q*b^k := by rw [← Nat.add_mul,split,T]
  have total : T b k+b^k=b*b^k := by
    rw [T,← Nat.succ_mul,show (b-1).succ=b by omega]
  have same (j : Nat) (left : t ≤ j) (right : j ≤ b^k) :
      f (T b k+j)=m*b^(k+1)+x (q*b^k+j) := by
    induction j with
    | zero => rwa [show 0=t by omega]
    | succ j ih =>
      by_cases eq : j+1=t
      · rwa [eq]
      have prev := ih (by omega) (by omega)
      have l : T b k ≤ T b k+j := by omega
      have u : T b k+j < b*b^k := by omega
      have clock := remove (q:=m) (k:=k) (t:=T b k+j) hb (by omega) (by
        rw [Nat.pow_succ']; omega)
      rw [show T b k+j-m*b^k=q*b^k+j by omega] at clock
      have digit := remove (q:=m) (k:=k+1) (t:=f (T b k+j)) hb (by omega) (by
        rw [Nat.pow_succ' (n:=k+1)]; exact below _ l u)
      rw [show f (T b k+j)-m*b^(k+1)=x (q*b^k+j) by omega] at digit
      have step := path _ l u
      have ordinary := run.path (lo:=0) (hi:=q*b^k+j+1) (q*b^k+j) (Nat.zero_le _) (by omega)
      unfold Chart.positive at step ordinary
      rw [← Nat.add_assoc,← Nat.add_assoc (q*b^k)]
      omega
  have := same (b^k) time (Nat.le_refl _)
  rwa [← total,Nat.succ_mul q]

theorem key (fixed : Fixed b a allow L U N P) (pc : P c)
    (misses : ∀ c, P c → 0 < c.miss) : c.lead=0 ∧ c.gain=0 :=
  (fixed.kind pc).resolve_left (Nat.ne_of_gt (misses c pc))

theorem reference (fixed : Fixed b a allow L U N P)
    (misses : ∀ c, P c → 0 < c.miss) (hk : N ≤ k) (pc : P c) :
    ∃ y f, P y ∧ ExactPortion b a (T b k) (b*b^k) f ∧ f (T b k)+c.miss=Y b k ∧
      f (b*b^k)+y.miss=b*b^(k+1) ∧
      ∀ s, T b k ≤ s → s < b*b^k → f s < b*b^(k+1) := by
  obtain ⟨y,py,lo,hi,f,time,state,run,event⟩ := (fixed.turn k hk).next _ pc
  obtain ⟨lead,gain⟩ := key fixed pc misses
  obtain ⟨endLead,endGain⟩ := key fixed py misses
  have first : lo=T b k := by unfold T; omega
  have last : hi=b*b^k := by have := event.clock; omega
  subst lo hi
  rw [gain,Nat.add_zero] at state
  have value := event.value
  rw [endGain,Nat.add_zero] at value
  exact ⟨y,f,py,run,state,value,event.below⟩

/-- Every aligned miss implies alignment at the next simple cut,
including the transition from cell one to cell two. -/
theorem move (hb : 2 ≤ b) (fixed : Fixed b a allow L U N P)
    (misses : ∀ c, P c → 0 < c.miss) (run : Run b a x p) (hk : N ≤ k) (lt : q < b)
    (seen : Aligned b k P x q) : Aligned b k P x (q+1) := by
  obtain ⟨c,pc,eq⟩ := seen
  obtain ⟨y,f,py,path,init,state,below⟩ := reference fixed misses hk pc
  let m := b-1-q
  have split : m+q=b-1 := by unfold m; omega
  have start : Y b k=m*b^(k+1)+q*b^(k+1) := by rw [← Nat.add_mul,split,Y]
  have stop : b*b^(k+1)=m*b^(k+1)+(q+1)*b^(k+1) := by
    rw [← Nat.add_mul,show m+(q+1)=b by omega]
  have := finish (t:=0) hb run path below split (Nat.zero_le _)
    (by simp only [Nat.add_zero]; omega)
  exact ⟨y,py,by omega⟩

theorem across (hb : 2 ≤ b) (fixed : Fixed b a allow L U N P)
    (misses : ∀ c, P c → 0 < c.miss) (run : Run b a x p) (hk : N ≤ k)
    (seen : Aligned b k P x 1) (pos : 1 ≤ q) (top : q ≤ b) :
    Aligned b k P x q := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases eq : q=0
    · subst q
      exact seen
    exact move hb fixed misses run hk (by omega) (ih (by omega) (by omega))

theorem climb {j : Nat} (hb : 2 ≤ b) (fixed : Fixed b a allow L U N P)
    (misses : ∀ c, P c → 0 < c.miss) (run : Run b a x p) (hk : N ≤ k)
    (seen : Aligned b k P x 1) (later : k ≤ j) : Near b U j b x := by
  have first : Aligned b j P x 1 := by
    obtain ⟨n,rfl⟩ := Nat.le.dest later
    clear later
    induction n with
    | zero => exact seen
    | succ n ih =>
      obtain ⟨c,pc,state⟩ := across hb fixed misses run (by omega) ih (q:=b)
        (by omega) (Nat.le_refl _)
      refine ⟨c,pc,?_⟩
      rw [Nat.one_mul,Nat.one_mul,← Nat.add_assoc,Nat.pow_succ' (n:=k+n+1),
        Nat.pow_succ' (n:=k+n)]
      rw [Nat.pow_succ' (n:=k+n)] at state
      exact state
  obtain ⟨c,pc,state⟩ := across hb fixed misses run (by omega) first (q:=b)
    (by omega) (Nat.le_refl _)
  have tight := fixed.tight j (by omega) _ pc
  unfold Tight at tight
  have := gap_mono b U (by omega : j ≤ j+2)
  unfold Near
  omega

end Classification.General.PreMiss
