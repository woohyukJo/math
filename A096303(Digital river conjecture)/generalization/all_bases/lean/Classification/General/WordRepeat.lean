import Classification.General.WordRoute

/-! The path of signed lower bounds from zero through b^p-b^3.
All intermediate joins are at exact multiples of b^4. -/
namespace Classification.General.LowerWord
open ExitEval

variable {J : Job} {i t n h s : Nat}

def entryAt (J : Job) (i t : Nat) : Int := t + J.initial (atIndex J i t)

theorem on_grid (mem : J ∈ roster) (start : i%J.groups=J.g)
    (div : J.b^4 ∣ t) : (t+i)%J.groups=J.g := by
  have inc := Nat.dvd_trans (spacing mem).2.2.1 div
  rw [← Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd inc,Nat.zero_add,start]

theorem at_start (mem : J ∈ roster) (start : i%J.groups=J.g)
    (div : J.b^4 ∣ t) :
    height J.b t (startAt J (t+i)) = entryAt J i t := by
  have sp := spacing mem
  have idx : (t+i)%J.ell%J.groups = J.g := by
    rw [Nat.mod_mod_of_dvd _ sp.2.1,on_grid mem start div]
  have bnd := (initial_bounds mem (Nat.mod_lt _ sp.1) idx).2.2.1
  have := (clearance mem).1
  unfold height startAt point entryAt atIndex
  omega

theorem whole (mem : J ∈ roster) (test : check J = true) (start : i%J.groups=J.g)
    (div : J.b^4 ∣ t) :
    Route J t (t+J.b^4) (entryAt J i t) (entryAt J i (t+J.b^4)) := by
  have sp := spacing mem
  have hd := Nat.dvd_add div (Nat.dvd_refl _)
  have idx : atIndex J (t+i) (J.b^4) % J.groups = J.g := by
    rw [atIndex,Nat.mod_mod_of_dvd _ sp.2.1,show J.b^4+(t+i)=t+J.b^4+i by omega]
    exact on_grid mem start hd
  have cap : J.initial (atIndex J (t+i) (J.b^4)) ≤ -↑J.clearance :=
    (initial_bounds mem (Nat.mod_lt _ sp.1) idx).2.2.1
  have room := (clearance mem).1
  have fit : J.clearance ≤ endAt J (t+i)+1 := by unfold endAt point; omega
  have endpt : height J.b t (endAt J (t+i)) = entryAt J i (t+J.b^4) := by
    have eq : atIndex J i (t+J.b^4) = atIndex J (t+i) (J.b^4) := by
      unfold atIndex; rw [show t+J.b^4+i=J.b^4+(t+i) by omega]
    rw [entryAt,eq,height,endAt,point]
    omega
  have proof := (ready mem test (on_grid mem start div)).route div fit (by omega)
  rwa [at_start mem start div,endpt] at proof

theorem repeated (mem : J ∈ roster) (test : check J = true) (start : i%J.groups=J.g)
    (n : Nat) : Route J 0 (n*J.b^4) (entryAt J i 0) (entryAt J i (n*J.b^4)) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨Nat.le_refl _,fun _ => entryAt J i 0,Int.le_refl _,
      by rw [Int.sub_self]; exact Int.dvd_zero _,rfl,by intros; omega⟩
  | succ n ih =>
    rw [Nat.succ_mul]
    exact ih.append (whole mem test start (Nat.dvd_mul_left _ n))

theorem last (mem : J ∈ roster) (test : check J = true) (start : i%J.groups=J.g)
    (div : J.b^4 ∣ t) (cut : t+(J.b^4-J.b^3)=s) :
    Route J t s (entryAt J i t) ((s:Int)+J.offset (atIndex J i s)) := by
  have hb := base mem
  have large := Nat.pow_le_pow_right (by omega : 0 < J.b) (by decide : 3 ≤ 4)
  have sp := spacing mem
  have inc := Nat.dvd_trans sp.2.2.1 (Nat.dvd_add div (Nat.dvd_refl _))
  have selected : (atIndex J i s + J.b^3)%J.groups=J.g := by
    rw [atIndex,← Nat.mod_add_mod,Nat.mod_mod_of_dvd _ sp.2.1,Nat.mod_add_mod,
      show s+i+J.b^3=t+J.b^4+i by omega,← Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd inc,
      Nat.zero_add,start]
  have inside : atIndex J i s < J.ell := Nat.mod_lt _ sp.1
  have step : atIndex J i s % J.stride=J.g%J.stride := by
    rw [← selected,Nat.mod_mod_of_dvd _ sp.2.2.2.1,← Nat.add_mod_mod,
      Nat.mod_eq_zero_of_dvd sp.2.2.2.2,Nat.add_zero]
  have cap := (middle_bounds mem inside step).2.2.1
  have room := (setup mem).2.2.2.2.2.2.2.2.1
  have eq : atCut J (t+i) = J.deficit (atIndex J i s) := by
    rw [atCut,atIndex,atIndex,show J.b^4-J.b^3+(t+i)=s+i by omega]
  have debt : (atCut J (t+i) : Int) = ↑(J.b^3 : Nat)-1-J.offset (atIndex J i s) := by
    rw [eq,Job.deficit]; omega
  have p := (part mem test (on_grid mem start div)).route div (by omega) (by omega)
  rw [at_start mem start div,cut] at p
  rwa [show height J.b t (atCut J (t+i)) = (s:Int)+J.offset (atIndex J i s) by
    unfold height; omega] at p

theorem route (mem : J ∈ roster) (test : check J = true) (start : i%J.groups=J.g)
    (deep : 4 ≤ h) (cut : s+J.b^3=J.b^h) :
    Route J 0 s (entryAt J i 0) ((s:Int)+J.offset (atIndex J i s)) := by
  have hb := base mem
  have big := Nat.pow_le_pow_right (by omega : 0 < J.b) (by decide : 3 ≤ 4)
  let n := J.b^(h-4)-1
  have full : n*J.b^4 + J.b^4 = J.b^h := by
    rw [← Nat.succ_mul,show n.succ=J.b^(h-4) by
      have := Nat.pow_pos (n:=h-4) (by omega : 0 < J.b); unfold n; omega,
      ← Nat.pow_add,Nat.sub_add_cancel deep]
  exact (repeated mem test start n).append
    (last mem test start (Nat.dvd_mul_left _ n) (by omega))

end Classification.General.LowerWord
