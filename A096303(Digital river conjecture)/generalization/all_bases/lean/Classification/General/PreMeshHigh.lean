import Classification.General.PreNextCore
import Classification.General.PreHigh

/-!
The signed entry at the next speed price. The first two negative
updates are enough to absorb even a deficit of three halves of the
digit budget. Once on the high-price barrier no information about
the signs of the discarded prefix is needed.
-/
namespace Classification.General.PreMesh
open Matched PreHigh PreNext

variable {r : Obstruction.Row} {b m n a t i h : Nat} {x : Nat → Int} {p : Int}

theorem short_digits (hb : 128 ≤ b) (hm : 24 ≤ m) {y : Nat}
    (small : y < 2*((b-1)*m)) : 8*digits b y ≤ (b-1)*m := by
  let k := m/8
  have room : 2 ≤ k-1 := by unfold k; omega
  have low := Reverse.power_affine (by omega : 2 ≤ b) (a:=16) (c:=32)
    (k:=2) (by decide) (Nat.le_trans (by decide : 16*2+32 ≤ 128^2)
      (Nat.pow_le_pow_left hb _)) room
  have enough : 2*m ≤ b^(k-1) := by unfold k at *; omega
  have bound := Nat.mul_le_mul (Nat.sub_le b 1) enough
  rw [Nat.mul_left_comm,← Nat.pow_succ',show (k-1).succ=k by omega] at bound
  have digit := digits_power_bound (by omega : 2 ≤ b) (Nat.lt_of_le_of_lt
    (Nat.le_refl y) (Nat.lt_of_lt_of_le small bound))
  have fit := Nat.mul_le_mul_left (b-1) (show 8*k ≤ m by unfold k;omega)
  rw [Nat.mul_left_comm] at fit
  omega

theorem signed_start (hb : 128 ≤ b) (hm : 24 ≤ m)
    (price : 3 ≤ a) (space : 2 ≤ n)
    (start : -(3:Int)*↑((b-1)*m : Nat) ≤ 2*x 0) (run : Run b m a n x) :
    ∃ t ≤ 2, 0 ≤ x t ∧ Safe b a t (x t) := by
  by_cases first : 0 ≤ x 0
  · exact ⟨0,by decide,first,by unfold Safe;rw [Nat.mul_zero];omega⟩
  have left := run 0 (by omega)
  rw [PreNext.step,if_neg first,digits_zero,show 0+1=1 by rfl] at left
  have dig := short_digits hb hm (by omega : (-1-x 0).toNat < 2*((b-1)*m))
  by_cases second : 0 ≤ x 1
  · exact ⟨1,by decide,second,by unfold Safe;rw [Nat.mul_one];omega⟩
  have right := run 1 (by omega)
  rw [PreNext.step,if_neg second,digits_small (by omega) 1 (by omega),show 1+1=2 by rfl] at right
  have dig' := short_digits hb hm (by omega : (-1-x 1).toNat < 2*((b-1)*m))
  have large := Nat.mul_le_mul_left (b-1) hm
  refine ⟨2,Nat.le_refl _,by omega,?_⟩
  rw [Safe,Nat.mul_two]
  omega

theorem advance (hr : r ∈ Obstruction.rows) (hb : 128 ≤ r.b)
    (price : PreTail.low r+3 ≤ a) (cap : a ≤ r.b)
    (ok : Group r i p) (norm : Chart.Normal r.b a ⟨0,x 0⟩ p)
    (run : Run r.b m a (r.b^h) x)
    (miss : ∀ j < r.b^h, x j < ↑(r.b^(h+1):Nat))
    (early : t < r.b^h) (live : 0 ≤ x t) (safe : Safe r.b a t (x t)) :
    ∃ u, t < u ∧ u ≤ r.b^h ∧ 0 ≤ x u ∧ Safe r.b a u (x u) := by
  have action (j : Nat) (lt : j < r.b^h) (above : 0 ≤ x j) :
      x (j+1) = Chart.positive r.b a j (x j).toNat := by rw [run _ lt,PreNext.step,if_pos above]
  have move := action t early live
  by_cases next : Safe r.b a (t+1) (x (t+1))
  · refine ⟨t+1,by omega,early,?_,next⟩
    by_cases head : t=0
    · rw [Chart.positive,head,digits_zero] at move
      rw [head]
      omega
    have big := Nat.le_mul_of_pos_right r.b (show 0 < t by omega)
    rw [Safe,Nat.mul_succ] at next
    omega
  have high : t < (x t).toNat/r.b := by
    apply Nat.lt_of_not_ge
    intro under
    exact next (ordinary (checked_ceiling hr) hb price cap ok (run.normal (by omega) norm (Nat.le_of_lt early))
      safe live move under)
  obtain ⟨k,T,watch,start,span,above,_,limit⟩ := broken hb (by omega) high move next
  have lt : T < r.b^h := by
    apply Nat.lt_of_mul_lt_mul_left (a:=r.b)
    rw [← Nat.pow_succ',Nat.succ_eq_add_one]
    have := miss t early
    omega
  have room : T+2 ≤ r.b^h := by
    simpa only [Nat.one_mul] using watch.room (by omega : 1 < r.b)
      (by rwa [Nat.one_mul] : T < 1*r.b^h)
  have := quarter hr
  have fall : Drop r.b k T t a x :=
    ⟨watch,by omega,start,span,limit,fun j _ u => action j (by omega)⟩
  obtain ⟨s,l,u,restored,positive⟩ := fall.restore
  exact ⟨s,l,by omega,positive _ l (Nat.le_refl _),restored⟩

theorem high (hr : r ∈ Obstruction.rows) (hb : 128 ≤ r.b)
    (price : PreTail.low r+3 ≤ a) (cap : a ≤ r.b) (hi : 24 ≤ n) (i : Nat) :
    Lower r.b a (Group r i) n := by
  intro m p x levels ok norm low _ run miss
  have full : r.b^(n-1)*r.b = r.b^n := by rw [← Nat.pow_succ,show (n-1).succ=n by omega]
  have limit : 2 ≤ r.b^(n-1) := Nat.le_trans (by omega : 2 ≤ n-1)
    (Nat.le_of_lt (pow_grows (by omega) _))
  obtain ⟨t,ht,pos,safe⟩ := signed_start hb (by omega) (by omega) limit low run
  have endAt (s : Nat) (le : s ≤ r.b^(n-1)) (live : 0 ≤ x s) (good : Safe r.b a s (x s)) :
      Safe r.b a (r.b^(n-1)) (x (r.b^(n-1))) := by
    generalize eq : r.b^(n-1)-s = k
    induction k using Nat.strongRecOn generalizing s with
    | ind k ih =>
      by_cases stop : s=r.b^(n-1)
      · rwa [← stop]
      obtain ⟨u,more,lt,onLine,next⟩ := advance hr hb price cap ok norm run
        (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]) (by omega) live good
      exact ih (r.b^(n-1)-u) (by omega) u lt onLine next rfl
  have final := endAt t (by omega) pos safe
  rw [Safe,Nat.mul_comm,full] at final
  have := Nat.mul_le_mul_left (r.b-1) hi
  omega

end Classification.General.PreMesh
