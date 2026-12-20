import Quaternary.Descent
namespace Quaternary

def drift (h : Nat) := 4^h - 3*h - 2

def point (h t : Nat) (y : Int) :=
  ((((5*4^h+(4^h-t))*4^h : Nat) : Int) + y).toNat

theorem rowDigits (h q : Nat) (hq : q < 4^h)
    (y : Nat) (hy : y < 4^h) :
    s ((5*4^h+q)*4^h+y) = 2+s q+s y := by
  have h4 : s 5 = 2 := by
    change s (4*1+1) = 2
    rw [s_mul_four_add_one, small 1 (by decide)]
  rw [s_prefix _ h _ hy, s_prefix _ h _ hq, h4]

theorem rowStep (h t : Nat) (hh : 12 ≤ h) (ht : t+1 < 4^h)
    (y : Int) (hl : -(4^h : Nat) ≤ y) (hu : y < (4^h : Nat)) :
    T (drift h) (point h (t+1) y) = point h t (update (3*h) 1 t y) := by
  have ha := linear h (by omega)
  let q := 4^h - (t+1)
  have hq : 0 < q ∧ q < 4^h := by unfold q; omega
  have hq' : s q + s t = 3*h := by
    rw [show q = 4^h-1-t by unfold q; omega]
    exact s_compl h t (by omega)
  have hq'' : s (q-1) + s (t+1) = 3*h := by
    rw [show q-1 = 4^h-1-(t+1) by unfold q; omega]
    exact s_compl h _ ht
  have nxt : (5*4^h+(4^h-t))*4^h = (5*4^h+q)*4^h+4^h := by
    rw [show 5*4^h+(4^h-t) = 5*4^h+q+1 by unfold q; omega,Nat.succ_mul]
  have prv : (5*4^h+q)*4^h = (5*4^h+(q-1))*4^h+4^h := by
    conv => lhs; rw [show 5*4^h+q = 5*4^h+(q-1)+1 by omega,Nat.succ_mul]
  unfold T point drift update
  rw [nxt]
  rw [show 4^h-(t+1) = q by rfl]
  split
  · rw [show (((5*4^h+q)*4^h : Nat) + y).toNat = (5*4^h+q)*4^h+y.toNat by omega,
        rowDigits h q hq.2 _ (by omega)]
    omega
  · let w := (-1-y).toNat
    have hw : w < 4^h := by unfold w; omega
    have hc := s_compl h w hw
    rw [show (((5*4^h+q)*4^h : Nat) + y).toNat = (5*4^h+(q-1))*4^h+(4^h-1-w)
        by unfold w; omega, rowDigits h (q-1) (by omega) _ (by omega)]
    unfold w at *
    omega




theorem rowRun (h : Nat) (hh : 12 ≤ h) (n i : Nat) (hi : i+n ≤ 4^(h/2))
    (z : Int) (hl : -(radius h i : Int) ≤ z) (hu : z ≤ radius h i) :
    iter (T (drift h)) n (point h n z) = (point h 0 (run (3*h) 1 0 n z)) ∧
      run (3*h) 1 0 n z < (4^h : Nat) := by
  have hbound := radius_lt (i := i) hh (by omega)
  induction n generalizing i z with
  | zero => exact ⟨rfl, by rw [run]; omega⟩
  | succ n ih =>
    have hp : 4^(h/2) ≤ radius h i := Nat.le_add_right _ _
    have he := rowStep h n hh (by omega) z (by omega) (by omega)
    have hn := advance (K := 3*h) (e := 1) (n := n) hh (by omega) (by decide) (by omega) hl hu
    obtain ⟨hr,hz⟩ := ih (i+1) (by omega) _ hn.1 hn.2 (radius_lt hh (by omega))
    simp only [run, Nat.zero_add]
    rw [iter,he]
    exact ⟨hr,hz⟩

end Quaternary
