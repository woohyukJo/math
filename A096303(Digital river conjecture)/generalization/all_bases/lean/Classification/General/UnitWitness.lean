import Classification.General.UnitCell
import Classification.General.WideHalf

/-!
A unit line, even in the weaker exact-portion sense of Realizes,
forces success at every phase of the group at arbitrarily large
common orders. Four digits of relative precision suffice.
-/
namespace Classification.General.UnitTurn

open Matched LinePortion Physical.Post

variable {b n h g m K t : Nat} {d p : Int} {x : Nat → Nat} {allow : Int → Prop}
  {r : Obstruction.Row} {D : Requests.Data}

theorem close (hb : 2 ≤ b) (w : Witness b h h 4 d allow x)
    (l : b^(h-4) ≤ t) (u : t+b^(h-4) ≤ b^h) :
    x t ≤ t+3*b^(h-4) ∧ t ≤ x t+3*b^(h-4) := by
  have err := w.accuracy t l u
  rw [← Int.ofNat_mul,← Int.ofNat_mul] at err
  have pos : 0 < b^h := Nat.pow_pos (by omega)
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_add]
    omega
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_add]
  omega

theorem mesh (hb : 4 ≤ b) (hn : 1 ≤ n) :
    3*b^(n+3-4) < b^n ∧ 2*b^n < b^(n+1) ∧ 2*b^(n+2) < b^(n+3) := by
  have pos : 0 < b := by omega
  refine ⟨?_,WidePrice.double_lt (by omega) n,WidePrice.double_lt (by omega) (n+2)⟩
  have lt := Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (n:=n+3-4) pos)
  rwa [← Nat.pow_succ',show (n+3-4).succ = n by omega] at lt

theorem no_witness (mem : (r,D) ∈ rows)
    (hn : 8 ≤ n) (cost : d ≤ 1) (peak : LinearPeak r.b d K (Group r g))
    (room : ∃ j, 2*j+1 ≤ n+1 ∧ K*((r.b-1)*(n+2)+1+1) < r.b^j)
    (small : (r.b-1)*(n+1) < r.b^(n+1)) (target : Group r g p)
    (loss : Loss r.b d p (n+1)) (w : Witness r.b (n+3) (n+3) 4 d (Group r g) x) :
    False := by
  have hr := row mem
  have hb := (Obstruction.row_radix hr).1
  have pos : 0 < r.b := by omega
  obtain ⟨q,ok,norm⟩ := w.labels
  obtain ⟨m,hm,mb,tag⟩ := select_phase mem (by omega : 8 ≤ n+1) ok target
  let Y := m*r.b^(n+1)
  let S := Y-r.b^n
  let T := Y+r.b^(n+1)
  let E := r.b^(n+3-4)
  obtain ⟨err,wide,full⟩ := mesh (by omega : 4 ≤ r.b) (by omega : 1 ≤ n)
  change 3*E < _ at err
  have big : r.b^(n+1) ≤ Y := Nat.le_mul_of_pos_left _ hm
  have start : E ≤ S := by unfold S; omega
  have top : T ≤ r.b^(n+2) := by
    unfold T Y
    rw [← Nat.succ_mul,Nat.pow_succ' (n:=n+1)]
    exact Nat.mul_le_mul_right _ mb
  have last : T+E ≤ r.b^(n+3) := by unfold T at *; omega
  have sub : S ≤ Y := Nat.sub_le _ _
  have endtime : Y ≤ T := Nat.le_add_right _ _
  have accuracy (i : Nat) (li : S ≤ i) (ui : i ≤ T) :
      x i ≤ i+3*E ∧ i ≤ x i+3*E :=
    close (by omega) w (by change E ≤ i; omega) (by change i+E ≤ _; omega)
  have seg : ExactPortion r.b d S T x :=
    w.exactSteps.restrict start (Nat.le_sub_of_add_le last)
  have phase : PortionPhase r.b d S T x q :=
    norm.restrict start (Nat.le_sub_of_add_le last)
  have init : x S < Y := by
    have := (accuracy S (Nat.le_refl _) (by omega)).1
    unfold S at *
    omega
  have under (i : Nat) (li : S ≤ i) (ui : i < Y) : x i < T := by
    have := (accuracy i li (by omega)).1
    unfold T at *
    omega
  have entry := reset (by omega) hm mb cost (show Y=m*r.b^(n+1) from rfl) peak
    (rotates_group hr hn _) (seg.restrict (Nat.le_refl _) endtime) ok
    (phase.restrict (Nat.le_refl _) endtime) init under room
  have out := loss_cell (by omega) hm mb (show Y=m*r.b^(n+1) from rfl) cost small
    (seg.restrict sub (Nat.le_refl _)) (phase.restrict sub (Nat.le_refl _)) tag entry
    (fun t l h => by have := (accuracy t (by omega) (Nat.le_of_lt h)).2; omega) loss
  have := (accuracy T (by omega) (Nat.le_refl _)).2
  unfold T at *
  omega

/-- The obstructing phase may vary freely with the order. -/
def Losses (r : Obstruction.Row) (d : Int) (g : Nat) : Prop :=
  ∃ N, ∀ k ≥ N, ∃ q, Group r g q ∧ Loss r.b d q k

theorem exclude (mem : (r,D) ∈ rows) (cost : d ≤ 1)
    (peak : LinearPeak r.b d K (Group r g)) (loss : Losses r d g) :
    ¬ Realizes r.b d 0 (Group r g) := by
  intro unit
  have hb := (Obstruction.row_radix (row mem)).1
  have base : 2 ≤ r.b := by omega
  obtain ⟨L,bad⟩ := loss
  obtain ⟨M,room⟩ := fit base K
  obtain ⟨J,tiny⟩ := affine_pow base (r.b-1) 0
  obtain ⟨h,j,f,large,_,same,w⟩ := unit 4
    (by have := pow_grows base 4; omega) (L+M+J+12)
  let n := h-3
  have he : h = n+3 := by unfold n; omega
  rw [show j=h by omega,he] at w
  obtain ⟨q,target,loss⟩ := bad (n+1) (by omega)
  exact no_witness mem (by omega) cost peak (room n (by omega))
    (by simpa using tiny (n+1) (by omega)) target loss w

end Classification.General.UnitTurn
