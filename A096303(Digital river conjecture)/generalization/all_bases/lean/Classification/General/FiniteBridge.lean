import Classification.General.JointIncreasing
import Classification.General.Assignment
import Classification.General.Joining
import Classification.General.Placement

/-! Merging an arbitrary finite list of early positions at a free carry.
This is the terminal construction of FiniteBridge, with two independent
uses of digit-sum interpolation. The number of steps does not depend on
the overshoots, coefficient, height progression or external drift. -/
namespace Classification.General

variable {b m M e u h0 d0 R K n q Q J η α : Nat} {A : Int}
  {τ w k ζ : Fin M → Nat}

def Translations (b n : Nat) (T : Nat → Int) : Prop :=
  (∀ i, 0 < i → i ≤ n → ((b-1 : Nat) : Int) ∣ T i) ∧
  (∀ i, 0 < i → b*i ≤ n → T (b*i) = T i)

/-- A common choice of the low offsets, independent of both large fields. -/
structure Ready (b d0 R n K m L c : Nat) (A : Int)
    {M : Nat} (τ w a y ζ : Fin M → Nat) : Prop where
  low : L < b^c
  phases : ∀ i, (y i+1)%m = 2^(n+1)*ζ i % m
  realize : ∀ v W, Layout b n K L ((b-1)*b^c) v W →
    ∃ (T : Nat → Int) (r : Fin M → Nat → Int), Translations b n T ∧
      ∀ i, DecreasingCertificate b d0 R (τ i) (w i) n (a i) W (y i) A (r i) T

theorem ready_compatible (S : PlacementSeed b e u h0 d0 R A) (hd : m ∣ b-1)
    (hm : m%2 = 1) (hQ : Q = b^q) (hn : n = b*Q-1) (room : 4*M+4 ≤ Q)
    (ht : ∀ i, 1 ≤ τ i ∧ τ i+4*M+4 ≤ Q)
    (hζ : ∀ i, ((ζ i : Int)+τ i+w i+A) % ↑m = (1 : Int) % ↑m)
    (pos : ∀ i, 1 ≤ k i)
    (coherent : ∀ i j, ζ i % m = ζ j % m → k i = k j)
    (hK : ∀ i, k i < K) :
    ∃ (y : Fin M → Nat) (L c : Nat),
      Ready b d0 R n K m L c A τ w (fun i => K-k i) y ζ := by
  have hb := S.base
  have hb2 : 2 ≤ b := by omega
  let j := Q+1+4*M+2
  have cap := Nat.mul_le_mul_right Q hb
  have hj : j ≤ n := by unfold j; omega
  have lower : Q+1 ≤ j := by unfold j; omega
  have ht' (i) : 1 ≤ τ i ∧ τ i ≤ n-j := by have := ht i; unfold j; omega
  let a0 := ((R : Int)+A).toNat
  let c0 := ((d0 : Int)+A).toNat
  have ha0 : (a0 : Int) = R+A := Int.toNat_of_nonneg S.initial
  have hc0 : (c0 : Int) = d0+A := Int.toNat_of_nonneg S.cost
  let x := fun i => leadRun b c0 (τ i) (leadStart b a0 (τ i) (w i)) (n-j)
  have phases (i) : (x i + 2^(n-j+1)*ζ i)%m = 0 :=
    lead_phase_int hb2 hd (ht i).1 ha0 hc0 S.residue_int S.padding (hζ i) (ht' i).2
  have same : ∀ i r, x i % m = x r % m → k i = k r :=
    fun i j e => coherent i j (odd_pow_two_cancel hm
      (lead_residue_eq (by omega) (phases i) (phases j) e))
  have hk (i) : 1 ≤ k i ∧ k i < K := ⟨pos i, hK i⟩
  obtain ⟨out, L0, free⟩ := assign_rows (l:=Q+1) hb hd hm
    (fun i => ⟨pos i, Nat.le_of_lt (hK i)⟩) same (by unfold j; omega) hj
  obtain ⟨z, L1, hz, peel⟩ := peel_exists hb hQ (Nat.le_trans lower hj) k out hk
  let L := L0+L1
  let C := (b-1)*b^L
  let y := fun i => C-1-z i
  let a := fun i => K-k i
  have hL := pow_grows hb2 L
  have ld : L < C := Nat.lt_of_lt_of_le hL (Nat.le_mul_of_pos_left _ (by omega))
  have hy (i) : z i + y i + 1 = C := by
    have h : z i ≤ L := Nat.le_trans (hz i) (Nat.le_add_left _ _)
    unfold y
    omega
  have ha (i) : k i + a i = K := Nat.add_sub_of_le (Nat.le_of_lt (hK i))
  have realize (v W) (layout : Layout b n K L C v W) :
      ∃ (T : Nat → Int) (r : Fin M → Nat → Int), Translations b n T ∧
      ∀ i, DecreasingCertificate b d0 R (τ i) (w i) n (a i) W (y i) A (r i) T := by
    have f := free L (Nat.le_add_right _ _) C v W layout
    obtain ⟨P,p,H⟩ := peel L (Nat.le_add_left _ _) C v W layout (Nat.dvd_mul_right _ _)
    obtain ⟨T,r,H1,H2,H3⟩ := join_decreasing hb hn hj ha0 hc0 ht' (fun _ => rfl) ha hy f H
    exact ⟨T,r,⟨H1,H2⟩,H3⟩
  obtain ⟨v,W,prelim⟩ := phase_layout hb2 n K hL
  obtain ⟨T,r,hT,cert⟩ := realize v W prelim
  exact ⟨y,L,L,hL,fun i => (cert i).phase hb2 hd prelim.multiple
    ha0 hc0 S.residue_int S.padding (hζ i) hT.1, realize⟩

theorem ready_decreasing (S : PlacementSeed b e u h0 d0 R A) (hd : m ∣ b-1)
    (hm : m%2 = 1) (hQ : Q = b^q) (hn : n = b*Q-1) (room : 4*M+4 ≤ Q)
    (ht : ∀ i, 1 ≤ τ i ∧ τ i+4*M+4 ≤ Q)
    (hζ : ∀ i, ((ζ i : Int)+τ i+w i+A) % ↑m = (1 : Int) % ↑m)
    (keys : ∀ i, LeastKey m η (ζ i) (k i)) (hK : ∀ i, k i < K) :
    ∃ (y : Fin M → Nat) (L c : Nat),
      Ready b d0 R n K m L c A τ w (fun i => K-k i) y ζ := by
  refine ready_compatible S hd hm hQ hn room ht hζ (fun i => (keys i).pos) ?_ hK
  exact fun i j e => (keys i).eq_of_mod (keys j) e rfl

theorem bounded_inputs (r : Fin M → Nat → Int) (n : Nat) :
    ∃ N, ∀ i j, j ≤ n → (r i j).toNat ≤ N := by
  obtain ⟨u,h⟩ := fin_bound (fun i : Fin (n+1) => (List.ofFn (fun k => (r k i.val).toNat)).sum)
  refine ⟨u,?_⟩
  intro i j hj
  apply Nat.le_trans _ (h ⟨j, Nat.lt_succ_of_le hj⟩)
  change (r i j).toNat ≤ (List.ofFn (fun k => (r k j).toNat)).sum
  suffices ∀ (x : Nat) (t : List Nat), x ∈ t → x ≤ t.sum from
    this _ _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  intro x t
  induction t with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons, List.mem_cons]
    rintro (rfl|mem)
    · omega
    have := ih mem
    omega

/-- The prescribed rows are complete before either prefix is selected.
The same certificate therefore works at different external heights. -/
structure Packed (b d0 R n J K d limit : Nat) (A : Int) {M : Nat}
    (τ w k χ : Fin M → Nat) (T : Nat → Int) : Prop where
  small : ∀ i, χ i ≤ limit
  run : ∀ {e P Y H Λ U X W v Z l : Nat}, limit < l → limit < Λ →
    BridgePlacement b e P Y H d0 d Λ U X W v R n Z l A T →
    ∀ i, τ i < P → w i < P →
      term b e (Y - τ i*P - 1 - w i) (n+1+2*J-K+k i) = Y+X+χ i

/-- Fix every field that precedes the last interpolation. Different
target residues may be assigned to different labels. -/
theorem Ready.pack {c L : Nat} {a y : Fin M → Nat}
    (prepared : Ready b d0 R n K m L c A τ w a y ζ)
    (S : PlacementSeed b e u h0 d0 R A)
    (hD : b-1 = 2^α*m) (hm : m%2 = 1) (hJ : 4*M ≤ J) (hkJ : K+α ≤ J)
    (hq : n = b^(q+1)-1) (maxK : (q+1)*K < J)
    (ha : ∀ i, 0 < a i ∧ a i+k i = K)
    (target : Fin M → Nat) (hk : ∀ i, 2^(k i)*ζ i % m = target i % m)
    (spare : Nat) :
    ∃ (d limit : Nat) (T : Nat → Int) (χ : Fin M → Nat),
      d0+u+1+spare ≤ d ∧ d%(b-1)=1 ∧ Translations b n T ∧
      (∀ i j, target i % m = target j % m → χ i = χ j) ∧
      Packed b d0 R n J K d limit A τ w k χ T := by
  have hb : 2 ≤ b := Nat.le_trans (by decide : 2 ≤ 3) S.base
  obtain ⟨z, v0, same, choose⟩ :=
    joint_increasing_of_cycle S.base hD hm hJ hkJ a y k ζ target ha prepared.phases hk
  obtain ⟨z0, bz⟩ := fin_bound z
  obtain ⟨p0, grow⟩ := layout_ready (n:=n) (K:=K) hb prepared.low
  let p := p0+v0
  let v := (b-1)*b^p
  obtain ⟨Z,block⟩ := joint_increasing_power (p:=p) hb choose (Nat.le_add_left _ _)
  obtain ⟨l0, pad⟩ := grow p (Nat.le_add_right _ _)
  let l := l0+v+z0+d0+u+spare
  let W := Z*b^l
  have layout : Layout b n K L ((b-1)*b^c) v W :=
    pad l (by unfold l; omega) Z block.pos block.multiple
      (by
        intro i t hi hi' _ tm
        have tq : t ≤ q := by
          by_cases h : q < t
          · have : b^(q+1) ≤ b^t := Nat.pow_le_pow_right (by omega : 0 < b) h
            have top := pow_grows hb (q+1)
            omega
          omega
        have le := Nat.mul_le_mul_right K (Nat.succ_le_succ tq)
        exact block.initial i hi (Nat.lt_of_le_of_lt (Nat.le_trans hi' le) maxK))
  have lhigh := pow_grows hb l
  obtain ⟨d,large,_,hd,merge⟩ := block.meet l
    (fun i => Nat.lt_of_le_of_lt (bz i) (by unfold l at *; omega))
    (by change v ≤ l; unfold l; omega)
  have span : d0+u+1+spare ≤ d := by unfold l at large; omega
  obtain ⟨T,r,hT,cert⟩ := prepared.realize v W layout
  obtain ⟨N,ub⟩ := bounded_inputs r n
  let χ := fun i => 2*J*W+z i
  let limit := N + (2*J*W + z0)
  have cap (i) : χ i ≤ limit := by
    have := bz i
    unfold χ limit
    omega
  refine ⟨d,limit,T,χ,span,hd,hT,fun i j eq => congrArg (2*J*W+·) (same i j eq),
    cap,?_⟩
  intro e' P Y H Λ U X W' v' Z' l' hL hΛ actual i ht hw
  have small (j) (_ : 1 ≤ j) (h : j ≤ n) : (r i j).toNat < b^l' := by
    apply Nat.lt_trans _ (pow_grows hb l')
    exact Nat.lt_of_le_of_lt (Nat.le_trans (ub i j h) (Nat.le_add_right _ _)) hL
  have top : χ i < b^Λ := Nat.lt_trans (Nat.lt_of_le_of_lt (cap i) hΛ) (pow_grows hb Λ)
  have htime : n+1+2*J-K+k i = n+1+(2*J-a i) := by have := ha i; omega
  have bound : term b d (a i*W+y i) (2*J-a i) < b^Λ := by rw [merge i]; exact top
  rw [htime, realize_bridge actual (cert i) small ht hw bound, merge i]

/-- Realize both digit constructions on every sufficiently late progression
chosen in advance. The width of the final translated point is below b^h. -/
theorem Ready.place {c L : Nat} {a y : Fin M → Nat}
    (prepared : Ready b d0 R n K m L c A τ w a y ζ)
    (S : PlacementSeed b e u h0 d0 R A)
    (hD : b-1 = 2^α*m) (hm : m%2 = 1) (hJ : 4*M ≤ J) (hkJ : K+α ≤ J)
    (hq : n = b^(q+1)-1) (maxK : (q+1)*K < J)
    (ha : ∀ i, 0 < a i ∧ a i+k i = K)
    (hk : ∀ i, 2^(k i)*ζ i % m = η % m) :
    ∀ H0, ∃ h Y z : Nat, H0 < h ∧ h%u = h0%u ∧
      b*b^(h+h) ≤ Y ∧ BridgeBoundary b e d0 h Y A ∧ z < b^h ∧
      (∀ i, τ i < b^h ∧ w i < b^h) ∧
      ∀ i, term b e (Y - τ i*b^h - 1 - w i) (n+1+2*J-K+k i) = Y+z := by
  have hb : 2 ≤ b := Nat.le_trans (by decide : 2 ≤ 3) S.base
  obtain ⟨d,limit,T,χ,large,hd,hT,same,pack⟩ :=
    prepared.pack S hD hm hJ hkJ hq maxK ha (fun _ => η) hk 0
  have common : ∃ z : Nat, z ≤ limit ∧ ∀ i, χ i = z := by
    by_cases hp : 0 < M
    · let r : Fin M := ⟨0,hp⟩
      exact ⟨χ r,pack.small r,fun i => same i r rfl⟩
    exact ⟨0,Nat.zero_le _,fun i => by have := i.isLt; omega⟩
  obtain ⟨z,hz,all⟩ := common
  obtain ⟨Λ, W', v', Z', l', hL, hΛ, place⟩ := S.prepare n d large hd T hT.1 hT.2 limit
  have top : z < b^Λ := Nat.lt_trans (Nat.lt_of_le_of_lt hz hΛ) (pow_grows hb Λ)
  obtain ⟨t0,ht⟩ := fin_bound τ
  obtain ⟨w0,hw⟩ := fin_bound w
  intro H0
  obtain ⟨h,Y,U,X,hh,hmod,hY,actual,edge⟩ := place (H0+t0+w0)
  have cap := pow_grows hb h
  have ht' (i) : τ i < b^h := Nat.lt_of_le_of_lt (ht i) (by omega)
  have hw' (i) : w i < b^h := Nat.lt_of_le_of_lt (hw i) (by omega)
  have hroom := actual.room
  refine ⟨h,Y,X+z,by omega,hmod,hY,edge,?_,fun i => ⟨ht' i, hw' i⟩,?_⟩
  · omega
  intro i
  rw [pack.run hL hΛ actual i (ht' i) (hw' i), all i, Nat.add_assoc]

/-- Terminal coalescence for a prescribed doubling target. The placement
can be taken arbitrarily far out on any specified progression of heights.
The formula for J permits the number of iterations in FiniteBridge (1). -/
theorem bridge_with_keys (hb : 3 ≤ b) (e : Nat) (A : Int)
    (hD : b-1 = 2^α*m) (hm : m%2 = 1)
    (hu : 0 < u) (h0 : Nat) (hq : 4*M+4 ≤ b^q)
    (ht : ∀ i, 1 ≤ τ i ∧ τ i+4*M+4 ≤ b^q)
    (hζ : ∀ i, ((ζ i : Int)+τ i+w i+A) % ↑m = (1 : Int) % ↑m)
    (keys : ∀ i, LeastKey m η (ζ i) (k i)) (hK : ∀ i, k i < K)
    (hj : 4*M ≤ J) (hα : K+α ≤ J) (hfit : (q+1)*K < J) :
    ∃ d0 : Nat, e < d0 ∧ ∀ H0 : Nat, ∃ h Y z : Nat, H0 < h ∧ h%u = h0%u ∧
      b*b^(h+h) ≤ Y ∧ BridgeBoundary b e d0 h Y A ∧ z < b^h ∧
      (∀ i, τ i < b^h ∧ w i < b^h) ∧
      ∀ i, term b e (Y-τ i*b^h-1-w i) (b^(q+1)+2*J-K+k i) = Y+z := by
  have hd : m ∣ b-1 := hD ▸ Nat.dvd_mul_left _ _
  obtain ⟨d0,R,S⟩ := placement_seed hb e u h0 hu A
  have hn : b^(q+1)-1 = b*b^q-1 := by rw [Nat.pow_succ, Nat.mul_comm]
  obtain ⟨y,L,c,prepared⟩ := ready_decreasing S hd hm rfl hn hq ht hζ keys hK
  have a (i : Fin M) : 0 < K-k i ∧ K-k i+k i=K := by
    have := hK i
    omega
  have hp : 1 ≤ b^(q+1) := Nat.pow_pos (by omega)
  have done := prepared.place S hD hm hj hα (q:=q) rfl hfit a (fun i => (keys i).hit)
  rw [Nat.sub_add_cancel hp] at done
  exact ⟨d0,S.after,done⟩

end Classification.General
