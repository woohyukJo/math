import Classification.General.PreWrapApproach

/-! A late reset leaves a short signed comparison. Its price parameter is D-d and its final phase is inherited from the four-word series. -/
namespace Classification.General.PreFast.Sync
open Matched
open Physical.Pre.Outer (Cost)
variable {b g k h n l m i j J V K L d w t lo hi u v R M H s q a T W C e B N U P Y X : Nat}
  {allow : Int → Prop} {p π A : Int} {x y : Nat → Nat} {f : Nat → Nat → Nat}

structure Ready (b h g K : Nat) (A : Int) (allow : Int → Prop) : Prop where
  room : Cost b h
  small : cost b K*h<b^h
  rot : ∀ j, 8≤j → Rotates (b^j) allow
  peak : LinearPeak b A K allow
  span : 25*((g:Int)-A)≤14*(b:Int)
  keep : PreUnitLift.Retain b 0 (20*b) h
  stage : ∃ T W, PreNext.Stage b (g+1) allow T W (h-3)
  law : Uniform b (h-3) g allow

theorem ready {r : Obstruction.Row} {P : PreTerminal.Mark → Prop}
    (hr : r ∈ Obstruction.rows) (price : PreTrack.Price r.b g (g+1))
    (words : PreMesh.Words r.b g (Group r i))
    (table : PreNext.Table r i (g+1) T W N P)
    (peak : LinearPeak r.b A K (Group r i))
    (span : 25*((g:Int)-A)≤14*(r.b:Int)) :
    ∃ H, ∀ h≥H, Ready r.b h g K A (Group r i) := by
  have := price.base
  obtain ⟨J,low⟩ := uniform price words (rotates_group hr (by decide) i)
  obtain ⟨B,limit⟩ := affine_pow price.hb (cost r.b K) 0
  obtain ⟨C,room⟩ := Physical.Pre.Outer.costs price.base
  obtain ⟨E,stay⟩ := PreUnitLift.retention price.hb 0 (by omega : 0<20*r.b)
  refine ⟨J+B+C+E+N+3,?_⟩
  intro h big
  exact ⟨room h (by omega),limit h (by omega),fun _ l => rotates_group hr l _,peak,span,
    stay h (by omega),⟨T,W,table.stages _ (by omega)⟩,low _ (by omega)⟩

def localPath (b h : Nat) (x : Nat → Nat) := Physical.Pre.Outer.shifted b h (shift b h x)
def finalTag (b h g d : Nat) (π : Int) (z : Nat → Int) :=
  Chart.phase (PreResetInner.coeff b g (b-1-d)) ⟨b^(h-1),z (b^(h-1))⟩ % ↑(b-1) =
    π%↑(b-1)

theorem local_end (R : Cost b h) (x : Nat → Nat) :
    localPath b h x (b^(h-1))=(x (b^(h+1)):Int)-↑(b^h:Nat) := by
  rw [localPath,Physical.Pre.Outer.shifted,Physical.Pre.Outer.full R,shift,drop,
    edge_eq (by have := R.base;omega),Nat.sub_zero]

theorem Series.finalTag (z : Series b h d g L allow π f) (R : Cost b h) :
    finalTag b h g d π (localPath b h (f 0)) := by
  have hb := z.base
  have := z.cap
  unfold Sync.finalTag
  rw [local_end R,← z.tag,Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have e := Int.dvd_sub (Int.dvd_sub (mul_mod (by omega : 2≤b) 1 (h+1))
    (mul_mod (by omega) 1 h)) (mul_mod (by omega) 1 (h-1))
  rw [Nat.one_mul,Nat.one_mul,Nat.one_mul] at e
  have dv := Int.dvd_refl (↑(b-1:Nat):Int)
  have sum := Int.dvd_sub (Int.dvd_sub e dv) dv
  simp only [Chart.phase,PreResetInner.coeff]
  rw [show (↑(f 0 (b^(h+1))):Int)-↑(b^h:Nat)-↑(b^(h-1):Nat)+
    (↑g-↑(b-1-d:Nat)+1-↑(b-1:Nat))-1-
    (↑(f 0 (b^(h+1)))-↑(b^(h+1):Nat)+↑(g+(d+0):Nat)-1)=
    (↑(b^(h+1):Nat)-↑(1:Nat)-(↑(b^h:Nat)-↑(1:Nat))-(↑(b^(h-1):Nat)-↑(1:Nat)))-
      ↑(b-1:Nat)-↑(b-1:Nat) by omega]
  exact sum

theorem Series.trace (z : Series b h d g L allow π f) (r : Ready b h g K A allow)
    (digit : delay b d<b) (late : Late b h d (f 0) s) :
    PreResetInner.Trace b h g (b-1-d) (cost b K) allow (localPath b h (f 0)) ∧
    ∀ i≤b^(h-1), -↑((b-1)*h:Nat)-↑(h/1000:Nat)≤localPath b h (f 0) i ∧
      localPath b h (f 0) i≤↑(cost b K*h:Nat) := by
  let x := shift b h (f 0)
  let T := edge b (h-1)
  have hb := z.base
  have deep := r.room.positive
  have rot := r.rot h (by omega)
  have last := edge_eq (by omega : 2≤b) h
  have eq : T+b^(h-1)=b^h := Physical.Pre.Outer.full r.room
  obtain ⟨j,first,p,ok,path,tag,past⟩ := z.shifted late rot
  have near (i : Nat) (l : j≤i) (u : i≤b^h) : 2*b^h≤2*x i+b^(h-1) := by
    unfold x shift drop
    rw [Nat.sub_zero]
    exact z.near late r.room r.keep (past i l) (by omega)
  obtain ⟨U,V,st⟩ := r.stage
  obtain ⟨t,start,before,hit⟩ := approach hb deep z.cap st r.law first ok path tag near
  change t≤T at before
  have cap (i : Nat) (l : j≤i) (u : i≤b^h) : x i≤b^h+cost b K*h := by
    unfold x shift drop
    rw [Nat.sub_zero]
    exact z.ceiling late rot r.peak r.span digit r.small (past i l) (by omega)
  have both (i : Nat) (hi : i≤b^(h-1)) :
      -↑((b-1)*h:Nat)-↑(h/1000:Nat)≤localPath b h (f 0) i ∧
      localPath b h (f 0) i≤↑(cost b K*h:Nat) := by
    have lower := Physical.Pre.Outer.retain hb (by omega) (by omega : t≤T+i)
      (by omega : T+i≤b^h) (path.restrict start (by omega)) (Nat.le_refl _)
      (Nat.le_trans hit (Nat.le_add_right _ _)) r.room.tight
    have upper := cap (T+i) (by omega) (by omega)
    change -_ - _ ≤ (x (T+i):Int)-↑(b^h:Nat) ∧ (x (T+i):Int)-↑(b^h:Nat)≤_
    change b^h≤x (T+i)+_ at lower
    omega
  refine ⟨⟨fun i _ lt => (both i (by omega)).1,fun i _ lt => (both i (by omega)).2,?_,?_⟩,both⟩
  · intro i _ lt
    exact Physical.Pre.Outer.signed_digit (g:=g) (d:=b-1-d) r.room r.small lt
      (cap (T+i) (by omega) (by omega)) (path (T+i) (by omega) (by omega))
  refine ⟨_,r.rot (h-1) (by omega) T (Nat.dvd_mul_left _ _) p ok,?_⟩
  intro i _ lt
  exact Physical.Pre.Outer.signed_tag r.room (tag (T+i) (by omega) (by omega))

end Classification.General.PreFast.Sync
