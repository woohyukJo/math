import Classification.General.PreTrackAdvance

/-! The signed first passage of MeshTracking §§2–4. For a price
between one and b units above the short witness, the first
miss has bounded deficit. The initial height has no upper bound. -/
namespace Classification.General.PreTrack
open Matched

variable {b g a i m n : Nat} {x : Nat → Int} {p : Int}
    {r : Obstruction.Row} {allow : Int → Prop}

/-- A uniform deficit bound independent of the order and of the
nonnegative part of the starting height. -/
theorem bounded_of_step_le (price : Price b g a) (words : PreMesh.Words b g allow)
    (rotate : Rotates (b^(meshExtra b+23)) allow) (long : 5*reserve b+26 ≤ n)
    (order : m=n ∨ m=n+1) (ok : allow p)
    (norm : ∀ t, t≤b^(n-1) → Chart.Normal b a ⟨t,x t⟩ p)
    (low : -(3:Int)*↑((b-1)*m:Nat) ≤ 2*x 0)
    (path : ∀ t, t<b^(n-1) → -↑(b^m:Nat)≤x t → PreNext.step b m a t (x t)≤x (t+1))
    (miss : ∀ t < b^(n-1), x t < ↑(b^n:Nat)) :
    (↑(b^n:Nat):Int)-x (b^(n-1)) ≤ ↑(5*reserve b+1:Nat) := by
  have pos : 1 ≤ n := by omega
  have deep : meshExtra b+25<n := by
    have := pow_grows price.hb (meshExtra b+25)
    unfold reserve at long;omega
  have run : Mission b g a (n-1) m p x :=
    ⟨price,by omega,norm,path,by rwa [Nat.sub_add_cancel pos]⟩
  have space : 5*reserve b ≤ b^(n-1+1) := by
    rw [Nat.sub_add_cancel pos]
    have := pow_grows price.hb n
    omega
  have origin : Arrival b (n-1) m 0 (m-1) x := by
    have := pow_grows price.hb (n-1)
    refine ⟨Nat.zero_le _,by intro; omega,by omega,Nat.dvd_zero _,by intro; omega,?_⟩
    rw [offset,Nat.add_zero,Nat.mul_zero,Nat.sub_add_cancel (by omega : 1 ≤ m)]
    unfold radius floor
    omega
  have finish := run.success words ok rotate space origin
  rw [deficit,← Nat.pow_succ',show (n-1).succ=n by omega] at finish
  omega

theorem bounded (price : Price b g a) (words : PreMesh.Words b g allow)
    (rotate : Rotates (b^(meshExtra b+23)) allow) (long : 5*reserve b+26 ≤ n)
    (order : m=n ∨ m=n+1) (ok : allow p) (norm : Chart.Normal b a ⟨0,x 0⟩ p)
    (low : -(3:Int)*↑((b-1)*m:Nat) ≤ 2*x 0)
    (path : PreNext.Run b m a (b^(n-1)) x)
    (miss : ∀ t < b^(n-1), x t < ↑(b^n:Nat)) :
    (↑(b^n:Nat):Int)-x (b^(n-1)) ≤ ↑(5*reserve b+1:Nat) :=
  bounded_of_step_le price words rotate long order ok (fun t le => path.normal price.hb norm le)
    low (fun t lt _ => by rw [path t lt];exact Int.le_refl _) miss

theorem result (price : Price b g a) (words : PreMesh.Words b g allow)
    (rotate : Rotates (b^(meshExtra b+23)) allow) (long : 5*reserve b+26 ≤ n) :
    PreFourth.Lower b a allow n := by
  intro m p x order ok norm low path miss
  have := bounded price words rotate long order ok norm low path miss
  have := Nat.le_mul_of_pos_left n (by have := price.hb; omega : 0 < b-1)
  omega

theorem lower (hr : r ∈ Obstruction.rows) (hb : 128 ≤ r.b)
    (base : 6 ≤ g) (upper : g ≤ (r.b+1)/2+1) (fee : g+1 ≤ a) (cap : a ≤ g+r.b)
    (words : PreMesh.Words r.b g (Group r i)) :
    ∃ N, ∀ n ≥ N, PreFourth.Lower r.b a (Group r i) n := by
  have price : Price r.b g a :=
    ⟨hb,base,by omega,fee,cap⟩
  exact ⟨5*reserve r.b+26,fun n hn => result price words (rotates_group hr (by omega) i) hn⟩

theorem from_low (hr : r ∈ Obstruction.rows) (hb : 128 ≤ r.b)
    (base : 6 ≤ g) (upper : g ≤ PreTail.low r+1) (fee : g+1 ≤ a) (cap : a ≤ g+r.b)
    (words : PreMesh.Words r.b g (Group r i)) :
    ∃ N, ∀ n ≥ N, PreFourth.Lower r.b a (Group r i) n := by
  have := PreTail.low_bound (by omega : 3 ≤ r.b)
  exact lower hr hb base (by omega) fee cap words

end Classification.General.PreTrack
