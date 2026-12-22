import Classification.Decimal.Early.Pair
import Classification.Decimal.Early.Hold
import Classification.Decimal.Early.Sprint

namespace Classification.Decimal.Early
open Ascend

def Fast (m : Nat) := ∀ {i x : Nat}, i≤2 → allowed 5 i x=true →
  ∃ j y, j≤3*10^(m-1) ∧ 10^m≤y ∧ Path 5 i x j y

private theorem blockSum (a m : Nat) : D.s (a*10^m)=D.s a := by
  have h : D.s (a*10^m+0)=D.s a+D.s 0 := D.prefixSum a m _ (D.pow_pos _)
  simpa only [Nat.add_zero,D.s_zero] using h

/-- The prefix may increase up to the end of its decade without a carry. -/
private theorem appendDigits {a m n : Nat} (small : a<90) (lim : a%10+n≤10)
    (z : Nat) (lt : z<n*10^m) : D.s (a*10^m+z)=D.s (a*10^m)+D.s z := by
  let q := z/10^m
  have hi : q<n := (Nat.div_lt_iff_lt_mul (D.pow_pos m)).mpr lt
  have add (r : Nat) (hr : r<n) : D.s (a+r)=D.s a+D.s r := by
    rw [digit (by omega),digit (by omega),digit (by omega)]
    unfold sum;omega
  have g : D.s ((a+q)*10^m+z%10^m)=D.s (a+q)+D.s (z%10^m) :=
    D.prefixSum _ m _ (Nat.mod_lt _ (D.pow_pos m))
  rw [Nat.add_mul,Nat.add_assoc,Nat.mul_comm q,Nat.div_add_mod,add q hi] at g
  have h : D.s z=D.s q+D.s (z%10^m) := D.splitDigit z m
  rw [g,blockSum,h,Nat.add_assoc]

private theorem transfer {m a b i x c T E : Nat} (hm : 3≤m)
    (row : (a=3 ∧ b=10) ∨ (a=11 ∧ b=20) ∨ (a=14 ∧ b=30) ∨
      (a=1 ∧ b=10) ∨ (a=4 ∧ b=20))
    (lo : a/10*10*10^m≤i) (hi : i≤a*10^m) (top : b*10^m≤x) (ph : allowed 5 i x=true)
    (clock : a%10+T≤10) (space : b%10+E≤10) (price : c+D.s a=5+D.s b)
    (localPath : ∀ t v, t≤2 → allowed c t v=true →
      ∃ j y, j≤T*10^m ∧ E*10^m≤y ∧ Path c t v j y) :
    ∃ j y, a*10^m≤j ∧ j≤(a+T)*10^m ∧ (b+E)*10^m≤y ∧ Path 5 i x j y := by
  obtain ⟨t,v,time,high,p⟩ := pair hm row lo hi top
  have eq : c+D.s (a*10^m)=5+D.s (b*10^m) := by rw [blockSum,blockSum,price]
  have tag : allowed c t (v-b*10^m)=true := by
    have g := p.phase ph
    have := residue (a*10^m)
    have := residue (b*10^m)
    unfold allowed at g ⊢
    rw [decide_eq_true_eq] at g ⊢
    omega
  obtain ⟨j,y,lim,up,q⟩ := localPath t _ time tag
  obtain ⟨l,z,bound,hit,r⟩ := Speed.translate eq
    (appendDigits (by omega) clock) (appendDigits (by omega) space) q lim up
  rw [Nat.add_sub_of_le high] at r
  have := r.order
  rw [Nat.add_mul,Nat.add_mul]
  exact ⟨l,z,by omega,bound,hit,p.trans r⟩

theorem goThree {m a b i x : Nat} (hm : 3≤m)
    (row : (a=3 ∧ b=10) ∨ (a=14 ∧ b=30) ∨ (a=4 ∧ b=20))
    (lo : a/10*10*10^m≤i) (hi : i≤a*10^m) (top : b*10^m≤x) (ph : allowed 5 i x=true) :
    ∃ j y, a*10^m≤j ∧ j≤(a+(10-a%10))*10^m ∧ (b+(10-a%10))*10^m≤y ∧
      Path 5 i x j y := by
  apply transfer (c:=3) hm (by omega) lo hi top ph (by omega) (by omega)
  · rw [digit (by omega),digit (by omega)]
    unfold sum;omega
  intro t v time tag
  have div : 100 ∣ (10-a%10)*10^m :=
    Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 10 (by omega : 2≤m)) _
  exact alignedLower (by decide) div (Nat.mul_pos (by omega) (D.pow_pos _)) time tag
    (fun _ => .inl (by decide))

theorem goFive {m a b i x : Nat} (hm : 3≤m) (fast : Fast (m+1))
    (row : (a=11 ∧ b=20) ∨ (a=1 ∧ b=10))
    (lo : a/10*10*10^m≤i) (hi : i≤a*10^m) (top : b*10^m≤x) (ph : allowed 5 i x=true) :
    ∃ j y, a*10^m≤j ∧ j≤(a+3)*10^m ∧ (b+10)*10^m≤y ∧ Path 5 i x j y := by
  apply transfer (c:=5) hm (by omega) lo hi top ph (by omega) (by omega)
  · rw [digit (by omega),digit (by omega)]
    unfold sum;omega
  intro t v time tag
  rw [← Nat.pow_succ']
  exact fast time tag

end Classification.Decimal.Early
