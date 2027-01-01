import Classification.General.PreNextGrid

/-! Projection of the last and penultimate records. Although the
parent launch may start signed, both of the selected absolute
events and their intervening segment are ordinary. -/
namespace Classification.General.PreNext
open PreTerminal (Event Mark Link)

variable {b k a q T W t : Nat} {allow : Int → Prop} {p : Int}
    {x : Nat → Int} {c : Mark}

namespace Stage
variable (s : Stage b a allow T W k)
include s

theorem project (run : Launch b a (k+1) p x) (ok : allow p) (pos : 1 ≤ q) (hq : q < b)
    (event : Event ((q+1)*b^k) ((q+1)*b^(k+1)) 0 t (nat x) c) :
    Record b a allow k c := by
  obtain ⟨left,right,high⟩ := s.last_cell run ok hq event
  have clock := event.clock
  have state := event.value
  have start := (s.grid run ok (Nat.le_of_lt hq)).1
  have low := start.low
  have initial := start.high
  rw [origin,if_neg (by omega : q ≠ 0)] at low
  rw [if_neg (by omega : q ≠ 0)] at initial
  have guard := (s.full run ok hq).safe
  rw [Nat.succ_mul] at clock
  rw [Nat.succ_mul] at state
  unfold nat at state
  let u := t-q*b^k
  have span : u ≤ b^k := by unfold u; omega
  have below (j : Nat) (lt : j < u) : piece b k q x j < ↑(b^(k+1):Nat) := by
    have := event.below (q*b^k+j) (Nat.zero_le _) (by unfold u at lt; omega)
    rw [Nat.succ_mul] at this
    unfold nat at this
    unfold piece
    omega
  have steps : Run b (k+1) a u (piece b k q x) := by
    intro j lt
    have edge := run.local_step s.hb hq (by omega : j < b^k)
      (Int.le_of_lt (guard j (by omega))) (below j lt)
    rwa [origin,if_neg (by omega : q ≠ 0)] at edge
  let z := extend b (k+1) a u (piece b k q x)
  have launch : Launch b a k ((2:Int)^(q*b^k)*p) z :=
    ⟨run.child s.hb (Nat.le_of_lt hq),low,initial,steps.extend _⟩
  refine ⟨_,z,u,s.rot _ (Nat.dvd_mul_left _ q) p ok,launch,Nat.zero_le _,
    by unfold u; omega,?_,event.kind,?_⟩
  · rw [nat,show z u=piece b k q x u from extend_eq (Nat.le_refl _)]
    rw [piece,show q*b^k+u=t by unfold u; omega]
    omega
  intro j _ lt
  rw [nat,show z j=piece b k q x j from extend_eq (Nat.le_of_lt lt)]
  have := below _ lt
  have := s.square
  omega

private theorem last (event : Event (b^(k+1)) (b^(k+2)) 0 t (nat x) c) :
    Event ((b-1+1)*b^k) ((b-1+1)*b^(k+1)) 0 t (nat x) c := by
  have := s.base
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b),← Nat.pow_succ' (n:=k),
    ← Nat.pow_succ' (n:=k+1)]
  exact event

theorem down (present : Record b a allow (k+1) c) : Record b a allow k c := by
  obtain ⟨p,x,t,ok,run,event⟩ := present
  have := s.base
  exact s.project run ok (by omega) (by omega) (s.last event)

theorem prev (present : Record b a allow (k+1) c) :
    ∃ y, Record b a allow k y ∧ Link b a k y c := by
  obtain ⟨p,x,t,ok,run,event⟩ := present
  have := s.base
  let j := (b-1)*b^k
  let Y := (b-1)*b^(k+1)
  obtain ⟨u,y,_,prior⟩ := PreTerminal.first (x:=nat x) (T:=j) (Y:=Y) (D:=Y)
    (Nat.zero_le _) (Nat.le_add_left _ _)
  have before : Event ((b-2+1)*b^k) ((b-2+1)*b^(k+1)) 0 u (nat x) y := by
    rw [show b-2+1=b-1 by omega]
    exact prior
  have py := s.project run ok (by omega) (by omega) before
  obtain ⟨firstCut,_,_⟩ := s.last_cell run ok (by omega) before
  obtain ⟨secondCut,_,_⟩ := s.last_cell run ok (by omega) (s.last event)
  have start := prior.clock
  unfold j at start
  have clock := event.clock
  have stop : t ≤ b^(k+1) := by omega
  have live (i : Nat) (l : u ≤ i) (r : i ≤ t) : 0 ≤ x i := by
    by_cases early : i ≤ (b-1)*b^k
    · exact s.live run ok (by omega : 1 ≤ b-2) (by omega)
        (by omega) (by rw [show b-2+1=b-1 by omega]; exact early)
    exact s.live run ok (by omega : 1 ≤ b-1) (by omega) (by omega)
      (by rw [Nat.sub_add_cancel (by omega : 1 ≤ b),← Nat.pow_succ' (n:=k)]; exact Nat.le_trans r stop)
  refine ⟨y,py,u,t,nat x,prior.clock,prior.value,run.steps.ordinary stop live,?_⟩
  rw [← Nat.pow_succ' (n:=k),← Nat.pow_succ' (n:=k+1)]
  exact ⟨by omega,event.clock,event.value,event.kind,fun i _ lt => event.below i (Nat.zero_le _) lt⟩

end Stage
end Classification.General.PreNext
