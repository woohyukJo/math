import Ternary.Descent
namespace Ternary

def drift (h : Nat) := 3^h - 2*h - 2

def point (h t : Nat) (y : Int) :=
  ((((4*3^h+(3^h-t))*3^h : Nat) : Int) + y).toNat

theorem rowDigits (h q : Nat) (hq : q < 3^h)
    (y : Nat) (hy : y < 3^h) :
    s ((4*3^h+q)*3^h+y) = 2+s q+s y := by
  have h4 : s 4 = 2 := by
    change s (3*1+1) = 2
    rw [s_mul_three_add_one, small 1 (by decide)]
  rw [s_prefix _ h _ hy, s_prefix _ h _ hq, h4]

theorem rowStep (h t : Nat) (hh : 12 ≤ h) (ht : t+1 < 3^h)
    (y : Int) (hl : -(3^h : Nat) ≤ y) (hu : y < (3^h : Nat)) :
    T (drift h) (point h (t+1) y) = point h t (update (2*h) 1 t y) := by
  have ha := linear h (by omega)
  let q := 3^h - (t+1)
  have hq : 0 < q ∧ q < 3^h := by unfold q; omega
  have hq' : s q + s t = 2*h := by
    rw [show q = 3^h-1-t by unfold q; omega]
    exact s_compl h t (by omega)
  have hq'' : s (q-1) + s (t+1) = 2*h := by
    rw [show q-1 = 3^h-1-(t+1) by unfold q; omega]
    exact s_compl h _ ht
  have nxt : (4*3^h+(3^h-t))*3^h = (4*3^h+q)*3^h+3^h := by
    rw [show 4*3^h+(3^h-t) = 4*3^h+q+1 by unfold q; omega,Nat.succ_mul]
  have prv : (4*3^h+q)*3^h = (4*3^h+(q-1))*3^h+3^h := by
    conv => lhs; rw [show 4*3^h+q = 4*3^h+(q-1)+1 by omega,Nat.succ_mul]
  unfold T point drift update
  rw [nxt]
  rw [show 3^h-(t+1) = q by rfl]
  split
  · rw [show (((4*3^h+q)*3^h : Nat) + y).toNat = (4*3^h+q)*3^h+y.toNat by omega,
        rowDigits h q hq.2 _ (by omega)]
    omega
  · let w := (-1-y).toNat
    have hw : w < 3^h := by unfold w; omega
    have hc := s_compl h w hw
    rw [show (((4*3^h+q)*3^h : Nat) + y).toNat = (4*3^h+(q-1))*3^h+(3^h-1-w)
        by unfold w; omega, rowDigits h (q-1) (by omega) _ (by omega)]
    unfold w at *
    omega




theorem rowRun (h : Nat) (hh : 12 ≤ h) (n i : Nat) (hi : i+n ≤ 3^(h/2))
    (z : Int) (hl : -(radius h i : Int) ≤ z) (hu : z ≤ radius h i) :
    Reaches (drift h) (point h n z) (point h 0 (run (2*h) 1 0 n z)) ∧
      run (2*h) 1 0 n z < (3^h : Nat) := by
  have hbound := radius_lt (i := i) hh (by omega)
  induction n generalizing i z with
  | zero => exact ⟨reaches_refl _ _, by rw [run]; omega⟩
  | succ n ih =>
    have hp : 3^(h/2) ≤ radius h i := Nat.le_add_right _ _
    have he := rowStep h n hh (by omega) z (by omega) (by omega)
    have hstep : Reaches (drift h) (point h (n+1) z)
        (point h n (update (2*h) 1 n z)) := ⟨1,he⟩
    have hn := advance (K := 2*h) (e := 1) (n := n) hh (by omega) (by decide) (by omega) hl hu
    obtain ⟨hr,hz⟩ := ih (i+1) (by omega) _ hn.1 hn.2 (radius_lt hh (by omega))
    simp only [run, Nat.zero_add]
    exact ⟨reaches_trans hstep hr,hz⟩

def Arrival (h : Nat) := ∀ x ≤ 2*(3^h*3^h), ∃ z, Within (2*h) z ∧
  Reaches (drift h) x (point h (U (2*h)) z)

theorem localCertificate (h : Nat) (hh : 12 ≤ h)
    (arr : Arrival h) (hc : Collapse (2*h) 1) :
    ∃ J < 3^(2*h+2), ∀ x ≤ 2*(drift h+(2*h+2)), Reaches (drift h) x J := by
  have ha := linear h (by omega)
  have hb := Nat.le_mul_of_pos_left (3^h) (by omega : 0 < 3^h)
  obtain ⟨v,hv⟩ := hc
  have meet (x : Nat) (hx : x ≤ 2*(3^h*3^h)) :
      Reaches (drift h) x (point h 0 v) ∧ v < (3^h : Nat) := by
    obtain ⟨z,hz,hr⟩ := arr x hx
    obtain ⟨hn,hl,hu⟩ := beginRun (k := h) (by omega) hz
    have b := rowRun h hh (U (2*h)) 0 (by omega) z hl hu
    rw [hv z hz] at b
    exact ⟨reaches_trans hr b.1,b.2⟩
  refine ⟨point h 0 v, ?_, fun x hx => (meet x ?_).1⟩
  · have := (meet 0 (Nat.zero_le _)).2
    unfold point
    rw [show 2*h+2 = h+h+2 by omega, Nat.pow_add, Nat.pow_add,
        Nat.sub_zero, Nat.add_mul, Nat.mul_assoc]
    omega
  · unfold drift at hx
    omega

theorem conditional (base : Collapse 2187 0) (prep : Preparation)
    (arr : ∀ r, Arrival (scale (r+1))) : Statement := by
  apply removal
  intro n
  have h := scaleLower (n+1)
  have b := linear (scale (n+1)) (by omega)
  have p := grows (2*scale (n+1)+2)
  obtain ⟨J,hJ,hc⟩ := localCertificate _ (by omega : 12 ≤ scale (n+1))
    (arr n) (signedInduction base prep n).2
  exact ⟨drift (scale (n+1)),_,J,by unfold drift; omega,by omega,hJ,hc⟩

end Ternary
