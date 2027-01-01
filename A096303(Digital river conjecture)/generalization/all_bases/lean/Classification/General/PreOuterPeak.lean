import Classification.General.PreOuterFloor

/-! At any positive interval before the next cut the price becomes subcritical after two time prefixes are removed. -/
namespace Classification.General.Physical.Pre.Outer
open Launch Matched GroupTiming SiteTiming

variable {r : Obstruction.Row} {D : Requests.Data}
  {b H h L v j q i t T K N g m k n w s u d C : Nat} {A p : Int}
  {X : Nat → Int} {x : Nat → Nat} {allow : Int → Prop}

theorem tail (run : Free b h A allow X T (b^h)) (start : 0 ≤ X T)
    (upper : X T ≤ (↑(b*h:Nat):Int)) (price : A ≤ h)
    (lo : T ≤ t) (hi : t ≤ b^h) (pos : 0 ≤ X t)
    (base : 2 ≤ b) :
    ∃ s, T ≤ s ∧ s ≤ t ∧ (X s).toNat ≤ b*h ∧
      ExactPortion b A s t (fun i => (X i).toNat) ∧
      ∃ p, allow p ∧ PortionPhase b A s t (fun i => (X i).toNat) p := by
  have seek : ∃ s, T ≤ s ∧ s ≤ t ∧ (X s).toNat ≤ b*h ∧
      ∀ i, s ≤ i → i ≤ t → 0 ≤ X i := by
    induction t with
    | zero => exact ⟨0,lo,by omega,by rw [show 0=T by omega];omega,fun i l u => by rwa [show i=T by omega]⟩
    | succ t ih =>
      by_cases first : t+1=T
      · exact ⟨T,by omega,by omega,by omega,fun i l u => by rwa [show i=T by omega]⟩
      by_cases active : 0 ≤ X t
      · obtain ⟨s,l,u,sm,ok⟩ := ih (by omega) (by omega) active
        refine ⟨s,l,by omega,sm,?_⟩
        intro i l' u'
        by_cases last : i=t+1
        · rwa [last]
        exact ok _ l' (by omega)
      have eq := run.steps t (by omega) hi
      simp only [Chart.raw,if_neg active,Chart.negative] at eq
      have := Nat.succ_mul (b-1) h
      rw [show (b-1).succ=b by omega] at this
      exact ⟨t+1,lo,by omega,by omega,fun i l u => by rwa [show i=t+1 by omega]⟩
  obtain ⟨s,l,u,sm,ok⟩ := seek
  have seg : ExactPortion b A s t (fun i => (X i).toNat) := by
    intro i a b'
    rw [Int.toNat_of_nonneg (ok _ (by omega) b'),run.steps i (by omega) (by omega)]
    simp only [Chart.raw,if_pos (ok i a (by omega))]
  obtain ⟨p,pok,label⟩ := run.tag s l (by omega)
  exact ⟨s,l,u,sm,seg,p,pok,seg.phase base
    (by rw [Int.toNat_of_nonneg (ok _ (Nat.le_refl _) u)];exact label)⟩

theorem peak (hr : r ∈ Obstruction.rows) (depth : 10 ≤ h) (price : A ≤ h)
    (fit : q < r.b) (diff : A-q-D.floorMin+1 < r.b)
    (bound : LinearPeak r.b D.floorMin K (Group r i))
    (late : q*r.b^(h-1)+lag r.b h D.floorMin (A-q)<T)
    (run : Free r.b h A (Group r i) X T (r.b^h))
    (start : 0 ≤ X T) (upper : X T ≤ ↑(r.b*h:Nat))
    (l : T ≤ t) (u : t < cut r.b h q) :
    (X t).toNat ≤ K*(r.b+1)*h := by
  have hb := (Obstruction.row_radix hr).1
  have base : 2 ≤ r.b := by omega
  have room : cut r.b h q ≤ r.b^h := by
    have step := Nat.mul_le_mul_right (r.b^(h-1)) fit
    rwa [← Nat.pow_succ',show (h-1).succ=h by omega] at step
  by_cases pos : 0 ≤ X t
  · have stop := Nat.le_trans (Nat.le_of_lt u) room
    obtain ⟨s,ls,us,init,path,p,ok,tag⟩ := tail run start upper price l stop pos base
    have beginAt : q*r.b^(h-1) ≤ s := by omega
    have shifted := drop_top base (by omega) path beginAt stop
    have norm := drop_top_phase base (by omega) fit path tag us beginAt stop
    have good := rotates_group hr (by omega : 8 ≤ h-1) i _ (Nat.dvd_mul_left _ q) _ ok
    rw [cut,Nat.succ_mul] at u
    have top := first_piece hr depth diff bound (by omega) (Nat.sub_le_sub_right us _)
      (by omega) shifted good norm
    rw [drop_eval _ _ (Nat.le_trans beginAt us),drop_eval _ _ beginAt,Nat.sub_zero,Nat.sub_zero] at top
    rw [Nat.mul_assoc,Nat.succ_mul]
    exact Nat.le_trans top (Nat.mul_le_mul_left _ (by omega))
  omega

end Classification.General.Physical.Pre.Outer
