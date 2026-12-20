import ZeroCycle.Short.Unaligned
import ZeroCycle.Short.ShortGuard
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem guardOfRev {U u k : Nat} (h : R.Rev (-1) (D*k) U true)
    (room : U+2≤b^k) (digits : U+1≤b^u)
    (gap : U+1≤(D-1)*(D*(k-u))) (short : u≤k) : R.Guard k := by
  obtain ⟨f,g⟩ := h (-1) (by decide)
  refine ⟨U+1,u,fun i => f i+1,by omega,fun x hx => R.lowDigits _ _ (by omega),
    gap,short,?_,?_⟩
  · intro i _;have := g i;dsimp only;omega
  intro i _ x hx ph
  dsimp only at hx ⊢
  have := (g i).2.2 x (by omega) (fun _ => by rw [show (i:Int)-(-1)-1=i by omega];exact ph)
  omega

theorem moderate {k : Nat} (hk : 33≤k) (e : D*k≤R.B) : R.Guard k := by
  have g := carryTests D R.low R.maxD
  simp only [shortTests,Bool.and_eq_true,decide_eq_true_eq] at g
  have gap := g.2
  rw [← R.base] at gap
  have a := R.powPivot (C:=-1) (H:=D*k) 3 (by change D*k≤R.B+_;omega)
    (by have := R.squareLarge;omega) (R.revMono R.revOne.1 (by omega : (-1:Int)+1 ≤ 1)
      (Nat.le_refl _) (Nat.le_refl _))
  have := R.Blarge
  have := R.squareLarge
  have := R.Llarge
  have := R.low
  have := R.pow_mono (by omega : 4≤k)
  have bnd := Nat.mul_le_mul_left (D-1) (Nat.mul_le_mul_left D (by omega : 28≤k-4))
  unfold M B at *
  exact R.guardOfRev (u:=4) a (by omega) (by omega) (by omega) (by omega)

theorem carryLength (k p : Nat) (low : 3≤p) (h : b^p≤D*k) : 8*(p+2)+2≤k := by
  by_cases small : p=3
  · subst p
    change R.B≤_ at h
    have g := R.Blarge
    have m := R.squareLarge
    exact Nat.le_of_mul_le_mul_left (by omega : D*42≤D*k) R.dPos
  have d := R.base
  have e := R.pow_pos (p-1)
  have t : b*b^(p-1)=b^p := by
    rw [Nat.mul_comm,← Nat.pow_succ,show (p-1).succ=p by omega]
  have m : k>b^(p-1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=D)
    have q := congrArg (fun x => x*b^(p-1)) d
    dsimp only at q
    rw [Nat.succ_mul] at q
    omega
  have := R.linearGrowth (p-1) (by omega)
  omega

theorem gapArithmetic (k p : Nat) (l : 8*(p+2)+2≤k) :
    (b+1)*(D*k)+2 ≤ 2*((D-1)*(D*(k-(p+2)))) := by
  have d := R.low
  have q := R.base
  have a := Nat.mul_le_mul_left D l
  have b1 := Nat.mul_le_mul_left (D-4) a
  have b2 := Nat.mul_le_mul_right (D*(p+2)) (by omega : 2*(D-1)≤8*(D-4))
  have t := Nat.le_mul_of_pos_left (D*2) (by omega : 0<D-4)
  rw [Nat.mul_add D, Nat.mul_left_comm D 8,Nat.mul_add (D-4),
    Nat.mul_left_comm (D-4) 8] at b1
  rw [Nat.mul_assoc 2,Nat.mul_assoc 8] at b2
  rw [Nat.mul_sub D k (p+2),Nat.mul_sub (D-1) (D*k) (D*(p+2))]
  rw [Nat.sub_mul D 4 (D*k)] at b1
  rw [Nat.sub_mul D 1 (D*k),Nat.one_mul,q,Nat.add_mul,Nat.add_mul]
  omega

theorem guards (k : Nat) (hk : 4≤k) : R.Guard k := by
  by_cases tiny : k≤32
  · exact R.smallGuard hk tiny
  by_cases sm : D*k≤R.B
  · exact R.moderate (by omega) sm
  obtain ⟨p,l,r⟩ := R.ilog (D*k) (Nat.mul_pos R.dPos (by omega))
  have low : 3≤p := by
    by_cases t : p+1≤3
    · have a : b^(p+1)≤R.B := R.pow_mono t;omega
    omega
  have e := R.carryLength k p low l
  have f := R.gapArithmetic k p e
  have g := R.carryAligned p low
  have d := R.low
  have q := R.base
  have w := R.pow_pos p
  have bnd := R.pow_mono (by omega : p+2 ≤ k)
  have j := R.double (by omega : p+1<p+2)
  have v := R.double (by omega : p<p+1)
  have aux {P : Nat} (small : D*k ≤ P) (hi : P ≤ b^(p+1)) (s : R.s P≤2)
      (slope : 2*(P+b^p) ≤ (b+1)*(D*k)) : R.Guard k := by
    apply R.guardOfRev (k:=k) (U:=P+b^p) (u:=p+2) _ (by omega) (by omega) (by omega) (by omega)
    apply R.pivotRev (by omega : D*k≤P+D*(p+1))
    · intro x hx
      have := R.lowDigits (p+1) x (by omega)
      unfold F;omega
    exact R.revMono g (by omega) (Nat.le_refl _) (Nat.le_refl _)
  by_cases lt : D*k≤2*b^p
  · have u := R.prefixSum 2 p 0 w
    rw [Nat.add_zero,R.small 2 (by omega),R.s_zero,Nat.add_zero] at u
    have m := Nat.mul_le_mul (by omega : 6≤b+1) l
    exact aux lt (by omega) (by omega) (by omega)
  have m := Nat.mul_le_mul_left (b+1) (by omega : 2*b^p≤D*k)
  rw [Nat.mul_left_comm (b+1) 2,Nat.add_mul] at m
  have pwr : b*b^p=b^(p+1) := by rw [Nat.mul_comm,← Nat.pow_succ]
  exact aux (Nat.le_of_lt r) (Nat.le_refl _) (by rw [R.powSum];omega) (by omega)
end ZeroCycle.Short.Radix
