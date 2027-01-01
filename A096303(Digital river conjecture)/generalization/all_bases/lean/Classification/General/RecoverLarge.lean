import Classification.General.RecoverProcess
import Classification.General.RevBlockRequest
import Classification.General.PrefixWindow

/-! At high orders only the last contiguous segment below the pivot
needs a reverse graph estimate. At the pivot its bound is consumed
in at most b steps. No real logarithm is required. -/
namespace Classification.General.Recover

open RevBlock

variable {b W t i K R n j u E : Nat} {v : Nat → Int}
  {r : Obstruction.Row} {a : Int}

def height (b : Nat) := if b < 22 then 4 else 3

def factor (b : Nat) := if b < 32 then 40 else 100

theorem factor_pos (b : Nat) : 0 < factor b := by unfold factor; split <;> omega

private theorem charge_start (hb : 11 ≤ b) :
    factor b * ((b-1)*(height b+3)+1+b/4) ≤ b^(height b) := by
  unfold height factor
  by_cases small : b < 22
  · rw [if_pos small,if_pos (by omega : b < 32)]
    have square := Nat.mul_le_mul hb hb
    have high := Nat.mul_le_mul square hb
    have up := Nat.mul_le_mul_right b high
    rw [show b*b*b*b=b^4 by rw [Nat.pow_succ b 3,Nat.pow_succ b 2,Nat.pow_two]] at up
    change 11*11*11*b ≤ b^4 at up
    omega
  rw [if_neg small]
  have top : 22 ≤ b := by omega
  have estimate (t : Nat) (h : t ≤ b) : t*t*b ≤ b^3 := by
    rw [show b^3=b*b*b by rw [Nat.pow_succ b 2,Nat.pow_two]]
    exact Nat.mul_le_mul_right b (Nat.mul_le_mul h h)
  split
  · have := estimate 22 top
    omega
  · have := estimate 32 (by omega)
    omega

theorem charge_room (hb : 11 ≤ b) (hn : height b ≤ n) :
    factor b * ((b-1)*(n+3)+1+b/4) ≤ b^n := by
  induction n with
  | zero => unfold height at hn; split at hn <;> omega
  | succ n ih =>
    by_cases eq : n+1 = height b
    · rw [eq]; exact charge_start hb
    have prev := ih (by omega)
    have more : (b-1)*(n.succ+3)+1+b/4 ≤ 2*((b-1)*(n+3)+1+b/4) := by
      rw [show n.succ+3=(n+3)+1 by omega,Nat.mul_succ]
      have := Nat.le_mul_of_pos_right (b-1) (by omega : 0 < n+3)
      omega
    have g := Nat.mul_le_mul_left (factor b) more
    rw [Nat.mul_left_comm (factor b) 2] at g
    rw [Nat.pow_succ']
    exact Nat.le_trans g (Nat.mul_le_mul (by omega) prev)

theorem gain (hb : 11 ≤ b) (low : -↑(b/4 : Nat) ≤ a)
    (deep : b^(height b) ≤ K) (short : 1000*u < beta b*b*K) (lt : j < b) :
    1000 * tail b K j a u + ↑(beta b * K) ≤ 1000*(u:Int) := by
  have base : 2 ≤ b := by omega
  obtain ⟨n,hn,limit,upper⟩ := scaled_power_window base (Nat.succ_pos 0)
    (by rwa [Nat.one_mul] : 1*b^(height b) ≤ K)
  rw [Nat.one_mul] at limit upper
  have small : u < b*K := by
    rw [Nat.mul_assoc] at short
    unfold beta at short
    split at short <;> omega
  have fit : u < b^(n+2) := by
    rw [Nat.pow_succ' (n:=n+1)]
    exact Nat.lt_trans small (Nat.mul_lt_mul_of_pos_left upper (by omega))
  have count := digits_power_bound base fit
  have room := Nat.le_trans (charge_room hb hn) limit
  rw [show n+3=n+2+1 by omega,Nat.mul_succ] at room
  rw [tail,digits_small base _ lt]
  unfold factor at room
  unfold beta
  split at room <;> rename_i h
  · rw [if_pos h]
    omega
  rw [if_neg h]
  omega

theorem last_run (lt : t < W) (start : v t < 0) (endpt : 0 ≤ v W) :
    ∃ j, t ≤ j ∧ j < W ∧ v j < 0 ∧ ∀ u, j < u → u ≤ W → 0 ≤ v u := by
  induction W with
  | zero => omega
  | succ k ih =>
    by_cases negative : v k < 0
    · exact ⟨k,by omega,Nat.lt_succ_self _,negative,fun u l h =>
        by rwa [show u=k+1 by omega]⟩
    have earlier : t < k := by
      by_cases eq : t = k
      · rw [eq] at start; omega
      omega
    obtain ⟨j,l,h,neg,above⟩ := ih earlier (by omega)
    refine ⟨j,l,by omega,neg,?_⟩
    intro u lu hu
    by_cases eq : u=k+1
    · rwa [eq]
    exact above u lu (by omega)

namespace Process

variable (c : Process r a K W t i R v)
include c

theorem last_bound (hb : 11 ≤ r.b) (low : -↑(r.b/4 : Nat) ≤ a)
    (time : W ≤ t+(K+E)) (graph : Estimate r a E K) (endpt : 0 ≤ v W) :
    1000*(v W).toNat < beta r.b*r.b*K := by
  obtain ⟨j,enter,last,below,above⟩ := last_run c.clock c.first endpt
  have inj := c.entry _ enter last below
  have hD : (0 : Int) < ↑(r.b-1) := by omega
  have := Int.emod_nonneg (phase r i j - ↑(W-1-j : Nat) - a)
    (by omega : (↑(r.b-1) : Int) ≠ 0)
  unfold fresh at inj
  let f := fun t => (v t).toNat
  apply graph (lo:=j+1) (hi:=W) (f:=f) (by unfold f; omega) last (by omega)
  refine ⟨i,?_,?_,?_⟩
  · intro s l u
    unfold f
    rw [Int.toNat_of_nonneg (above _ (by omega) u)]
    exact (c.pre s (by omega) u (above s l (by omega))).1
  · intro s l u
    unfold f
    rw [Int.toNat_of_nonneg (above _ (by omega) u)]
    exact (c.pre s (by omega) u (above s l (by omega))).2
  intro s l u
  unfold f
  rw [Int.toNat_of_nonneg (above _ l (by omega)),show v s-↑(W-1-s : Nat)-a+1 =
    v s-(W:Int)+s-a+2 by omega]
  exact c.tags _ (by omega) (by omega)

theorem large (hb : 11 ≤ r.b) (low : -↑(r.b/4 : Nat) ≤ a)
    (time : W ≤ t+(K+E)) (len : r.b ≤ R)
    (deep : r.b^(height r.b) ≤ K) (graph : Estimate r a E K) :
    ∃ j, W ≤ j ∧ j ≤ W+R ∧ v j < 0 := by
  apply Classical.byContradiction
  intro none
  have live (j : Nat) (hj : j ≤ r.b) : 0 ≤ v (W+j) :=
    Int.le_of_not_gt (fun neg => none ⟨W+j,by omega,by omega,neg⟩)
  have first : 0 ≤ v W := live 0 (Nat.zero_le _)
  have up := c.last_bound hb low time graph first
  have law (j : Nat) (hj : j ≤ r.b) :
      1000*(v (W+j)).toNat + j*(beta r.b*K) < beta r.b*r.b*K := by
    induction j with
    | zero => simpa using up
    | succ j ih =>
      have prev := ih (by omega)
      have pos := live _ (by omega : j ≤ r.b)
      have pos' := live _ hj
      have drop := gain hb low deep (by omega :
        1000*(v (W+j)).toNat < beta r.b*r.b*K) hj
      have step := (c.post j (by omega) pos).1
      change 1000*(v (W+j+1)).toNat+(j+1)*(beta r.b*K)<_
      rw [Nat.succ_mul j (beta r.b*K)]
      change 0 ≤ v (W+j+1) at pos'
      omega
  have last := law r.b (Nat.le_refl _)
  rw [Nat.mul_left_comm r.b,← Nat.mul_assoc (beta r.b)] at last
  omega

end Process
end Classification.General.Recover
