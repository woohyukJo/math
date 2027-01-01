import Classification.General.PreUnitLiftRetain
import Classification.General.PreUnitLiftDescent

/-!
Adding mQ to a trajectory at coefficient a+m gives an exact trajectory
at a until the first attainment of (b-m)Q. After an attainment a
single application of retention suffices. Here Q=b^n.
-/
namespace Classification.General.PreUnitLift
open PreUnitRecord

variable {b m n d v K L U N t : Nat} {a : Int} {allow : Int → Prop}
  {x : Nat → Nat} {f : Nat → Int}

theorem label (hb : 2 ≤ b) (hm : m < b)
    (ad : Launch.Admissible b (a+m) allow 0 v) (n : Nat) :
    Launch.Admissible b a allow 0 ↑(m*b^n+v : Nat) := by
  obtain ⟨p,ok,norm⟩ := ad
  refine ⟨p,ok,?_⟩
  have eq : Chart.phase a ⟨0,↑(m*b^n+v)⟩ % ↑(b-1) =
      Chart.phase (a+m) ⟨0,↑v⟩ % ↑(b-1) := by
    have val := digits_mod hb (m*b^n)
    rw [digits_shift hb,digits_small hb _ hm] at val
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show Chart.phase a ⟨0,↑(m*b^n+v)⟩-Chart.phase (a+m) ⟨0,↑v⟩ =
        (↑(m*b^n : Nat):Int)-m by simp only [Chart.phase]; omega,
      ← Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.ofNat_emod,← Int.ofNat_emod,val]
  exact eq.trans norm

theorem shift (hb : 2 ≤ b) (hm : m < b)
    (init : f 0 = v) (start : x 0=m*b^n+v)
    (path : ExactPortion b a 0 (b^(n+1)) x)
    (stop : t ≤ b^(n+1)) (steps : Run b (a+m) 0 t f)
    (live : ∀ j < t, 0 ≤ f j) (below : ∀ j < t, f j < ↑((b-m)*b^n : Nat)) :
    (x t:Int)=↑(m*b^n : Nat)+f t := by
  have width : m*b^n+(b-m)*b^n=b^(n+1) := by
    rw [← Nat.add_mul,Nat.add_sub_of_le (Nat.le_of_lt hm),← Nat.pow_succ']
  induction t with
  | zero => omega
  | succ t ih =>
    have eq := ih (by omega) (fun j l u => steps j l (by omega))
      (fun j u => live j (by omega)) (fun j u => below j (by omega))
    have pos := live t (Nat.lt_succ_self _)
    have low := below t (Nat.lt_succ_self _)
    have digit := PreTerminal.remove (q:=m) (k:=n) (t:=x t) hb (by omega) (by omega)
    rw [show x t-m*b^n=(f t).toNat by omega] at digit
    have step := steps t (Nat.zero_le _) (Nat.lt_succ_self _) pos
    have next := path t (Nat.zero_le _) stop
    unfold Chart.positive at step next
    omega

/-- The lower bound is first proved conditionally on nonnegativity.
The induction over prefix sizes later supplies this premise. -/
theorem protected_end (stages : ∀ j ≥ N, Stage b a allow L U j) (large : N ≤ n)
    (keep : Retain b a K n) (pos : m < d) (top : d ≤ b)
    (ad : Launch.Admissible b (a+m) allow 0 v)
    (good : Success b a (m*b^n+v))
    (init : f 0=v) (steps : Run b (a+m) 0 (d*b^n) f)
    (live : ∀ j ≤ d*b^n, 0 ≤ f j) :
    (↑((d-m-1)*b^n : Nat):Int) ≤ f (d*b^n) := by
  have h := stages n large
  have hm : m < b := by omega
  have stop : d*b^n ≤ b^(n+1) := by rw [Nat.pow_succ']; exact Nat.mul_le_mul_right _ top
  have room : (d-m-1)*b^n+b^n=(d-m)*b^n := by
    rw [← Nat.succ_mul,show (d-m-1).succ=d-m by omega]
  by_cases hit : ∃ t ≤ d*b^n, ↑((b-m)*b^n : Nat) ≤ f t
  · obtain ⟨t,l,over⟩ := hit
    have fits : (b-m)*b^n ≤ b^(n+1) := by
      rw [Nat.pow_succ']; exact Nat.mul_le_mul_right _ (Nat.sub_le b m)
    have size : b^n/K ≤ (b-m)*b^n :=
      Nat.le_trans (Nat.div_le_self _ _) (Nat.le_mul_of_pos_left _ (by omega))
    have bound := (keep (by omega : a ≤ a+m) fits size l stop over
      (fun j _ => steps j (Nat.zero_le _)) _ l (Nat.le_refl _)).2
    have := Nat.div_le_self (b^n) K
    have := Nat.mul_le_mul_right (b^n) (Nat.sub_le_sub_right top m)
    omega
  obtain ⟨x,start,path,full⟩ := firm stages large good (label h.hb hm ad n)
  have near := full d top
  unfold Near at near
  have bound := shift h.hb hm init start path stop steps
    (fun j u => live j (Nat.le_of_lt u))
    (fun j u => Int.lt_of_not_ge (fun over => hit ⟨j,Nat.le_of_lt u,over⟩))
  have split : (d-m)*b^n+m*b^n=d*b^n := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (Nat.le_of_lt pos)]
  have := h.tiny
  omega

end Classification.General.PreUnitLift
