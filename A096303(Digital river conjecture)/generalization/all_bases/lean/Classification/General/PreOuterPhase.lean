import Classification.General.PreOuterChart

/-!
In the last reset words the exponent of two advances by the clock
origin, which is minus one modulo the number of groups. Thus the
pre-hold group governs the reset words before the next cut.
-/
namespace Classification.General.Physical.Pre.Outer

open Launch Matched

variable {r : Obstruction.Row} {b H h q v i j t T m : Nat}
  {C p y : Int} {X : Nat → Int} {allow : Int → Prop}

theorem advance_phase (hb : 2 ≤ b) (norm : Chart.Normal b C ⟨t,y⟩ p) :
    Chart.Normal b C ⟨t+1,Chart.raw b ((b-1)*h) C ⟨t,y⟩⟩ p := by
  have mult : (↑(b-1:Nat):Int) ∣ ↑((b-1)*h : Nat) :=
    ⟨h,Int.ofNat_mul _ _⟩
  have step : (↑(b-1:Nat):Int) ∣ Chart.raw b ((b-1)*h) C ⟨t,y⟩ - (2*y+C-t) := by
    simp only [Chart.raw,Chart.positive,Chart.negative]
    split
    · rename_i pos
      have := Int.dvd_sub (ExitEval.digit_dvd hb y.toNat) (ExitEval.digit_dvd hb t)
      rw [show ↑y.toNat+↑(digits b y.toNat)+C-↑(digits b t)-(2*y+C-t) =
        ((↑(digits b y.toNat):Int)-y.toNat)-(↑(digits b t)-t) by omega]
      exact this
    let w := (-1-y).toNat
    have := Int.dvd_sub (Int.dvd_sub mult (ExitEval.digit_dvd hb w))
      (ExitEval.digit_dvd hb (t+1))
    rw [show -1-(↑w+↑(digits b w)+↑(digits b (t+1))-↑((b-1)*h:Nat)-C)-(2*y+C-t) =
      (↑((b-1)*h:Nat):Int)-(↑(digits b w)-w)-(↑(digits b (t+1))-↑(t+1:Nat))
      by unfold w;omega]
    exact this
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  have tag := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp norm)
  simp only [Chart.phase] at tag ⊢
  rw [Int.pow_succ,Int.mul_comm _ 2,Int.mul_assoc]
  have exp := Int.dvd_trans tag (Int.dvd_mul_left 2 _)
  rw [show Chart.raw b ((b-1)*h) C (⟨t,y⟩ : Chart.State)-↑(t+1:Nat)+C-1-
      2*(2^t*p) = (Chart.raw b ((b-1)*h) C ⟨t,y⟩-(2*y+C-t))+
      2*(y-↑t+C-1-2^t*p) by omega]
  exact Int.dvd_add step exp

theorem Grid.alignment (G : Grid b H h q v) :
    (↑(b-1:Nat):Int) ∣ (↑(pivotHeight b H):Int)+origin b H h q v+4+v-q := by
  have hb := G.base
  have base : 2 ≤ b := by omega
  have cell := G.cell
  have last := G.last
  have a := ExitEval.digit_dvd base ((v+1)*b^H)
  have d := ExitEval.digit_dvd base ((q+1)*b^(h-1))
  have k := ExitEval.digit_dvd base ((b-4)*b^H)
  rw [digits_shift base,digits_small base _ last] at a
  rw [digits_shift base,digits_small base _ cell] at d
  rw [digits_shift base,digits_small base _ (by omega)] at k
  have link := G.close
  unfold cut at link
  have result := Int.dvd_add (Int.dvd_sub (Int.dvd_sub a d) k) (Int.dvd_refl (↑(b-1:Nat):Int))
  unfold pivotHeight
  rw [show (↑((b-4)*b^H:Nat):Int)+origin b H h q v+4+v-q =
    ((↑(v+1:Nat):Int)-↑((v+1)*b^H:Nat)-
       (↑(q+1:Nat)-↑((q+1)*b^(h-1):Nat))-(↑(b-4:Nat)-↑((b-4)*b^H:Nat)))+
       ↑(b-1:Nat) by omega]
  exact result

theorem Grid.group (G : Grid r.b H h q v) (hr : r ∈ Obstruction.rows)
    (hh : 8 ≤ H) (phase : Group r (Obstruction.nextGroup r.table i) p)
    (hi : i < r.groups) : Group r i ((2:Int)^(origin r.b H h q v)*p) := by
  have high := G.height
  have left := Nat.dvd_mul_left_of_dvd
    (Obstruction.groups_dvd_width hr (by omega : 8 ≤ h-1)) (q+1)
  have right := Nat.dvd_mul_left_of_dvd (Obstruction.groups_dvd_width hr hh) (v+1)
  let a := origin r.b H h q v
  have back : r.groups ∣ a+1 := by
    have eq := G.close
    rw [cut] at eq
    have h₁ := Nat.dvd_sub left right
    rwa [show (q+1)*r.b^(h-1)-(v+1)*r.b^H=a+1 by unfold a;omega] at h₁
  obtain ⟨k,step,rfl⟩ := phase
  refine ⟨a+k,?_,?_⟩
  · change k%r.groups=(i+1)%r.groups at step
    rw [← Nat.add_mod_mod,step,Nat.add_mod_mod,show a+(i+1)=a+1+i by omega,
      ← Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd back,Nat.zero_add,Nat.mod_eq_of_lt hi]
  rw [Nat.pow_add,Nat.mul_assoc,Int.ofNat_mul (2^a),Int.natCast_pow,Int.ofNat_two]

end Classification.General.Physical.Pre.Outer
