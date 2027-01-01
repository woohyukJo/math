import Classification.General.PreLong
import Classification.General.PreOuterEntry

/-! The last n+1 words form one chronological run on the pre-hold group. -/
namespace Classification.General.Physical.Pre.Outer
open Launch Matched GroupTiming SiteTiming

variable {r : Obstruction.Row} {D : Requests.Data}
  {b H h L v j q i t T K N g m k n w s u d C : Nat} {A p : Int}
  {X : Nat → Int} {x : Nat → Nat} {allow : Int → Prop}

theorem pack (hr : r ∈ Obstruction.rows) (hi : i < r.groups)
    (R : Room r.b H h K) (strip : Scale.Strip r.b H h)
    (pass : q+1 < r.b) (size : 2 ≤ n) (num : n+1 < r.b)
    (cost : A-q+4+n=(g:Int)+2) (count : n+2 ≤ PreLong.span g D.floorMin)
    (inside : T+r.b^(h-2)<cut r.b h q)
    (path : Free r.b h A (Group r (Obstruction.nextGroup r.table i)) X T (r.b^h))
    (cap : X (origin r.b H h q n) ≤ ↑(2*((r.b-1)*H):Nat))
    (safe : ∀ t, T ≤ t → t < r.b^h → ↑(r.b^H:Nat) ≤ 2*(X t+↑(pivotHeight r.b H:Nat))) :
    ∃ x : Nat → Nat → Nat, PreLong.Run r.b H g (Scale.L r.b H h) n D.floorMin
      (Group r i) x ∧ X (cut r.b h q-1)+↑(pivotHeight r.b H:Nat) = ↑(x n (r.b^H)) := by
  have base := R.base
  have large := R.large
  have data (v : Nat) (le : v ≤ n) : Grid r.b H h q v :=
    ⟨base,by have := R.deep;omega,pass,by omega⟩
  have originAt (v : Nat) (le : v ≤ n) : T ≤ origin r.b H h q v := by
    have G := data v le
    have := G.close
    have := G.fit
    omega
  have lower (v : Nat) (le : v ≤ n) (t : Nat) (ht : t ≤ r.b^H) :
      ↑(r.b^H:Nat) ≤ 2*atClock r.b H h q v X t := by
    have G := data v le
    have := G.close
    have := G.room
    have := originAt v le
    have := Nat.le_mul_of_pos_left (r.b^H) (show 1 ≤ v+1 by omega)
    exact safe _ (by omega) (by omega)
  let x := fun j => read r.b H h q X (n-j)
  refine ⟨x,⟨size,count,strip.lower,strip.upper,?_,?_,?_,?_⟩,?_⟩
  · intro j hj
    have part := data (n-j) (Nat.sub_le _ _)
    have free : Free r.b h (A+↑(0:Nat)) (Group r (Obstruction.nextGroup r.table i))
        X T (r.b^h) := by simpa using path
    have word := part.word hr hi (by omega) strip (originAt _ (Nat.sub_le _ _))
      free (fun t ht => by have := lower (n-j) (Nat.sub_le _ _) t ht;omega)
    rwa [show localPrice A 0 q (n-j)=(g:Int)+2-j by unfold localPrice;omega] at word
  · intro j hj
    have gr := data (n-(j+1)+1) (by omega)
    have step := gr.join X
    rwa [show n-(j+1)+1=n-j by omega] at step
  · simp only [x,read,atClock,Nat.sub_zero,Nat.add_zero]
    omega
  · intro j hj t ht
    have := lower (n-j) (Nat.sub_le _ _) t ht
    unfold x read
    omega
  · have val := lower 0 (by omega) (r.b^H) (Nat.le_refl _)
    simp only [x,Nat.sub_self]
    exact (data 0 (by omega)).last_value (by omega)

theorem build (mem : (r,D) ∈ Requests.records) (hi : i < r.groups)
    (estimate : Estimates r D i K)
    (bound : LinearPeak r.b D.floorMin C (Group r (Obstruction.nextGroup r.table i)))
    (R : Room r.b H h (C*(r.b+1))) (strip : Scale.Strip r.b H h)
    (deep : D.C.natAbs+r.b ≤ h)
    (low : ∀ A : Int, -↑r.b ≤ A → ∀ T X allow, Free r.b h A allow X T (r.b^h) →
      0 ≤ X T → ∀ t, T ≤ t → t < r.b^h → ↑(r.b^H:Nat) ≤ 2*(X t+↑(pivotHeight r.b H:Nat)))
    (top : j ≤ r.J) (order : j ≤ q) (fit : q < r.b) (place : Inside r D h j q T)
    (early : unitAt r D (Obstruction.nextGroup r.table i) < D.C+j-q)
    (path : Free r.b h (D.C+j) (Group r (Obstruction.nextGroup r.table i)) X T (r.b^h))
    (start : 0 ≤ X T) (init : X T ≤ (resetHeight r D j h : Int)) :
    ∃ n x, PreLong.Run r.b H (fastAt r D i) (Scale.L r.b H h) n D.floorMin
      (Group r i) x ∧ X (cut r.b h q-1)+↑(pivotHeight r.b H:Nat) = ↑(x n (r.b^H)) := by
  have hr := (List.of_mem_zip mem).1
  have cov := Requests.record_covered mem
  have base := R.base
  have := R.large
  have := R.deep
  have hg : Obstruction.nextGroup r.table i < r.groups := Nat.mod_lt _ (Obstruction.row_groups hr).1
  have := min_le_floor cov hg
  have := (unit_spec cov hg).1
  have width : (r.J:Int)+D.C-D.floorMin+2 ≤ r.b := cov.shape.2.2.2.2.2.2.2.2.2
  have := (room mem base).2
  have := prices mem base
  have := estimate.span
  have := estimate.gap
  have := Int.le_natAbs (a:=D.C)
  let n := ((fastAt r D i:Int)-(D.C+j-q)-2).toNat
  have num : n+1 < r.b := by unfold n;omega
  have G : Grid r.b H h q n := ⟨base,by omega,by omega,num⟩
  have charge : D.C+j ≤ (h:Int) := by omega
  have cost := Int.natAbs_add_le D.C (j:Int)
  have init' : X T ≤ ↑(r.b*h:Nat) := by
    have full : (r.b-1)*h+h=r.b*h := by rw [← Nat.succ_mul,show (r.b-1).succ=r.b by omega]
    unfold resetHeight at init
    omega
  have cap := R.initial G place.2 path (by omega)
    (fun _ l u => peak hr (by omega) charge fit (by omega) bound place.1 path start init' l u)
  exact ⟨n,pack hr hi R strip G.cell (by unfold n;omega) num (by unfold n;omega)
    (by unfold n PreLong.span;omega) place.2 path cap (low _ (by omega) _ _ _ path start)⟩

end Classification.General.Physical.Pre.Outer
