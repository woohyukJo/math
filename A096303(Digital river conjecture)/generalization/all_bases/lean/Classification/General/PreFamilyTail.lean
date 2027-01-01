import Classification.General.PreFamilySource

/-! After the first fast hit the entire tail is in a signed chart. The reverse margin can be made arbitrarily small relative to the order. -/
namespace Classification.General.PreFast
open Matched PreTag
variable {b g k h n l m i j J V K L d w t lo u v R M H s r Z C A : Nat}
  {allow : Int → Prop} {p π : Int} {x y : Nat → Nat}

namespace Sync

def level (b k : Nat) := (b-1)*(k+1)
def height (b k : Nat) (x : Nat → Nat) (i : Nat) := (x i:Int)-↑(b^(k+1):Nat)

structure Tail (b g k K L : Nat) (x : Nat → Nat) : Prop where
  live : ∀ i, b^k+1≤i+b^(k-1) → i≤b^k →
    -↑(level b k+level b k/K:Nat)≤height b k x i ∧
    height b k x i≤↑(PreTerminal.entry b L k)
  steps : ∀ i, b^k+1≤i+b^(k-1) → i<b^k →
    (x (i+1):Int)=Chart.positive b g i (x i)

theorem control (hb : 2≤b) (run : Path b g p lo x) (atCut : lo≤t) :
    PreNext.Control b k (level b k) t (b^k) (height b k x) := by
  intro j l r _
  have step := run.step j (by omega)
  have := digits_power_bound hb r
  unfold Chart.positive at step
  unfold level height
  rw [Nat.mul_succ]
  constructor
  · intro;omega
  intro neg
  have dig := digits_complement hb (k+1) (x j) (by omega)
  rw [Nat.mul_succ] at dig
  rw [show (-1-((x j:Int)-↑(b^(k+1):Nat))).toNat=b^(k+1)-1-x j by omega]
  omega

theorem tail {c : Int} (st : PreTerminal.Stage b g c allow L u k)
    (hk : 1≤k)
    (bound : Reverse.Bounded b 0 (level b k) (level b k+level b k/K))
    (size : level b k+level b k/K≤b^(k+1))
    (early : March.Early b g allow (k-1)) (src : Final b g allow π k lo x) :
    Tail b g k K L x := by
  obtain ⟨p,ok,_,launch⟩ := src
  unfold March.Early at early
  rw [Nat.sub_add_cancel hk,show k-1+2=k+1 by omega] at early
  obtain ⟨t,after,before,hit⟩ := early ok launch
  obtain ⟨_,two,_,high,run⟩ := launch
  have hb := st.base
  have := st.large
  have := pow_grows st.hb (k-1)
  have live : lo≤t := by omega
  have split : (b-1)*b^(k-1)+b^(k-1)=b^k := by
    rw [← Nat.succ_mul,show (b-1).succ=b by omega,← Nat.pow_succ',
      Nat.succ_eq_add_one,Nat.sub_add_cancel hk]
  refine ⟨?_,fun i l r => run.step i (by omega)⟩
  intro i left right
  have li : t≤i := by omega
  have above : 0≤height b k x t := by unfold height;omega
  have floor := (control st.hb run live).safe_to st.hb bound size
    (by omega) (Nat.le_refl _) li right
  have small : 20*x lo≤b^(k+1) := by
    have := Nat.mul_le_mul_right (b^k) (by omega : 80≤b)
    rw [Nat.pow_succ']
    omega
  have cap := st.cell (q:=0) (by omega) (run.portion (Nat.le_refl _)) ok
    (run.phase st.hb (Nat.le_refl _)) (by simp) (by omega : lo≤i)
    (by rw [Nat.one_mul];exact right) (by simp only [Nat.zero_mul];omega)
  rw [Nat.one_mul] at cap
  exact ⟨floor,by unfold height;omega⟩
end Sync

end Classification.General.PreFast
