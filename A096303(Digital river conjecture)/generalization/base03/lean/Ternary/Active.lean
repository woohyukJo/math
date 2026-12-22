import Ternary.Travel
namespace Ternary

def Landed (h x : Nat) := ∃ w, Band h w ∧ Reaches (drift h) x (point h (3^h) w)

theorem land {h x y : Nat} (r : Reaches (drift h) x y) (g : Landed h y) : Landed h x := by
  obtain ⟨w,b,s⟩ := g
  exact ⟨w,b,reaches_trans r s⟩

structure Context (h k H U J : Nat) : Prop where
  hk : 1094 ≤ k
  eq : h = 3^k
  size : Size h H U J
  bound : ∃ Q, 3*Q ≤ h ∧ Comparison 3 (2*k+2) Q

variable {h k H U J : Nat}

theorem Context.large (c : Context h k H U J) : 16*k+10 < h ∧ 1094 ≤ h ∧ 16*h+10 < 3^h := by
  have a := c.hk
  have b := linear k (by omega)
  rw [← c.eq] at b
  exact ⟨b,by omega,linear h (by omega)⟩

theorem landExit (c : Context h k H U J) {q x : Nat} (l : q ≤ x) (b : x < 3^h)
    (u : 4*x ≤ 3*3^h) : Landed h (row h 3 q (mirror h x)) := by
  have hh := c.large
  obtain ⟨t,w,lt,ht,a,r,d,e⟩ := activeExit hh.2.1 l b
  have late : J ≤ t-1 := by
    by_cases early : t ≤ J
    · have g := c.size.delay
      rw [Nat.mul_assoc] at g
      have p : 3^(h-1) ≤ 3^h := Nat.pow_le_pow_right (by decide) (by omega)
      have m := Nat.mul_le_mul (by omega : 2*h+1 ≤ 2*h+3) (by omega : t ≤ J+2)
      omega
    omega
  obtain ⟨y,hl,hu,hr⟩ := control c.hk c.eq activePrefix (by decide) c.size c.bound
    (t-1) (by omega) (fun _ => late) (mirror h w) (by unfold mirror; omega) (by unfold mirror; omega)
  rw [show t-1+1=t by omega,shiftBlock] at hr
  have z := c.size.peak
  have z' := c.size.small
  have p : 3^(h-1) ≤ 3^h := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨y,by unfold Band; omega,?_⟩
  have endEq : point h (3^h) y = row h 4 0 y := by simp [point,row]
  rw [endEq]
  exact reaches_trans e hr

theorem activeSmall (c : Context h k H U J) (q : Nat) (hq : q ≤ 1)
    (y : Int) (hl : 0 ≤ y) (hu : 2*y ≤ 5*h) : Landed h (row h 3 q y) := by
  have hh := c.large
  have d := s_le_of_lt_pow (k+1) y.toNat (by rw [Nat.pow_succ,← c.eq]; omega)
  let z := (F y.toNat:Int)+s q-2*h-1
  have e : Reaches (drift h) (row h 3 q y) (row h 3 (q+1) z) :=
    ⟨1,rowPositive hh.2.1 activePrefix (by omega) hl (by omega)⟩
  apply land e
  have sq := small q (by omega)
  by_cases neg : z < 0
  · let w := (-1-z).toNat
    have par := parity y.toNat
    have hw : q ≤ w ∧ w ≤ 2*h := by unfold w z at *; omega
    rw [← shiftRow,show ((3^h:Nat):Int)+z=mirror h w by unfold mirror w; omega]
    exact landExit c hw.1 (by omega) (by omega)
  have low : 0 ≤ z := by omega
  have up : 2*z ≤ (h:Int)+4*k+4 := by unfold z F; omega
  have b := s_le_of_lt_pow k z.toNat (by rw [← c.eq]; omega)
  have sq' := small (q+1) (by omega)
  let v := (F z.toNat:Int)+s (q+1)-2*h-1
  have r : Reaches (drift h) (row h 3 (q+1) z) (row h 3 (q+1+1) v) :=
    ⟨1,rowPositive hh.2.1 activePrefix (by omega) low (by omega)⟩
  apply land r
  have hv : -1-2*(h:Int) ≤ v ∧ v ≤ -1-((q+1:Nat):Int) := by unfold v F; omega
  let w := (-1-v).toNat
  rw [← shiftRow,show ((3^h:Nat):Int)+v=mirror h w by unfold mirror w; omega]
  exact landExit c (by unfold w; omega) (by unfold w; omega) (by unfold w; omega)

theorem activeLarge (c : Context h k H U J) (y : Int)
    (hl : (3^h : Nat) ≤ 4*(y+1)) (hy : 0 ≤ y) (hu : y < (3^h : Nat)) :
    Landed h (row h 3 0 y) := by
  let v := (mirror h y).toNat
  have e : y = mirror h v := by unfold v mirror; omega
  rw [e]
  exact landExit c (by omega) (by unfold v mirror; omega) (by unfold v mirror; omega)
end Ternary
