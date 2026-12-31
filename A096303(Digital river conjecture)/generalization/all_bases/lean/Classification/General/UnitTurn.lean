import Classification.General.WideRoster

/-!
At large orders any prescribed phase of a group can be selected by
a clock cut m*b^n with 1 ≤ m < b. The two modular multipliers below
are checked once per row. The induction in n is unbounded.
-/
namespace Classification.General.UnitTurn

open Matched GroupTiming Launch
open Physical Physical.Post

variable {r : Obstruction.Row} {D : Requests.Data} {n g i : Nat} {p q : Int}

def reach (r : Obstruction.Row) : Bool :=
  decide (r.ell < r.b) &&
    (List.range r.ell).any (fun j => j*r.b^8%r.ell == r.groups%r.ell) &&
    (List.range r.ell).any (fun u => u*r.b*r.groups%r.ell == r.groups%r.ell)

def cost (r : Obstruction.Row) (D : Requests.Data) :=
  (List.range r.groups).all (fun i =>
    !needed r i || !(postWidth D (next r i) == 3) || decide (D.C-1 ≤ 1))

theorem checked : rows.all (fun u => reach u.1 && cost u.1 u.2) = true := by
  decide +kernel

theorem ceiling (mem : (r,D) ∈ rows) (hi : i < r.groups) (use : needed r i = true)
    (width : postWidth D (next r i) = 3) : D.C-1 ≤ 1 := by
  have guard := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked _ mem)).2
  have low := List.all_eq_true.mp guard _ (List.mem_range.mpr hi)
  simpa only [use,width,beq_self_eq_true,Bool.not_true,Bool.false_or,
    decide_eq_true_eq] using low

theorem mult (mem : (r,D) ∈ rows) (hn : 8 ≤ n) :
    r.ell < r.b ∧ ∃ j, j*r.b^n%r.ell = r.groups%r.ell := by
  have check := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked _ mem)).1
  simp only [reach,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq] at check
  obtain ⟨⟨below,j,_,hit⟩,u,_,step⟩ := check
  refine ⟨below,?_⟩
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases low : n+1 = 8
    · rw [low]; exact ⟨j,hit⟩
    obtain ⟨z,hz⟩ := ih (by omega)
    refine ⟨u*z,?_⟩
    rw [Nat.pow_succ',show u*z*(r.b*r.b^n)=u*r.b*(z*r.b^n) by ac_rfl,
      ← Nat.mul_mod_mod,hz,Nat.mul_mod_mod,step]

private theorem move {L G P i j u : Nat}
    (pos : 0 < L) (hg : G ∣ L) (eq : i%G = j%G) (h : u*P%L = G%L) :
    ∃ m, 0 < m ∧ m ≤ L ∧ (m*P+i)%L = j%L := by
  let v := j+L*i
  have ge : i ≤ v := by have := Nat.le_mul_of_pos_left i pos; unfold v; omega
  have same : v%G = i%G := by
    unfold v
    rw [← Nat.add_mod_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd hg i),
      Nat.add_zero,eq]
  have divides : G ∣ v-i := by
    have form := Nat.mod_add_div v G
    have form' := Nat.mod_add_div i G
    have fix := Nat.mul_sub G (v/G) (i/G)
    exact ⟨v/G-i/G,by omega⟩
  obtain ⟨t,ht⟩ := divides
  let z := t*u
  have atZ : (z*P+i)%L = j%L := by
    have step : z*P%L = (v-i)%L := by
      rw [ht,Nat.mul_comm G t]
      unfold z
      rw [Nat.mul_assoc,← Nat.mul_mod_mod,h,Nat.mul_mod_mod]
    rw [← Nat.mod_add_mod,step,Nat.mod_add_mod,Nat.sub_add_cancel ge]
    unfold v
    rw [← Nat.add_mod_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right L i),Nat.add_zero]
  have choose : ∃ m, 0 < m ∧ m ≤ L ∧ m%L = z%L := by
    have lt := Nat.mod_lt z pos
    by_cases zero : z%L = 0
    · exact ⟨L,pos,Nat.le_refl _,by rw [zero,Nat.mod_self]⟩
    exact ⟨z%L,by omega,by omega,Nat.mod_mod _ _⟩
  obtain ⟨m,hm,top,mod⟩ := choose
  refine ⟨m,hm,top,?_⟩
  rw [← Nat.mod_add_mod,← Nat.mod_mul_mod,mod,Nat.mod_mul_mod,Nat.mod_add_mod,atZ]

theorem select_phase (mem : (r,D) ∈ rows) (hn : 8 ≤ n)
    (hp : Group r g p) (hq : Group r g q) :
    ∃ m, 0 < m ∧ m < r.b ∧ ((2:Int)^(m*r.b^n)*p) % ↑(r.b-1) = q % ↑(r.b-1) := by
  obtain ⟨i,hi,rfl⟩ := hp
  obtain ⟨j,hj,rfl⟩ := hq
  have hr := row mem
  have period := Obstruction.row_period hr
  obtain ⟨lt,u,h⟩ := mult mem hn
  obtain ⟨m,hm,top,step⟩ := move period.pos (Obstruction.row_groups hr).2.1
    (hi.trans hj.symm) h
  refine ⟨m,hm,by omega,?_⟩
  have he : 2^(m*r.b^n+i)*r.x%(r.b-1) = 2^j*r.x%(r.b-1) := by
    rw [← return_mod period.hit (m*r.b^n+i),step,return_mod period.hit]
  have cast := congrArg (fun z : Nat => (z : Int)) he
  dsimp only at cast
  rwa [Int.ofNat_emod,Int.ofNat_emod,Nat.pow_add,Nat.mul_assoc,Int.ofNat_mul (2^_),
    Int.natCast_pow,Int.ofNat_two] at cast

end Classification.General.UnitTurn
