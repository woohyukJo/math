import Classification.General.PreGraphStrip

/-! A low cut either bounds the final height or forces an actual first-price record one digit behind the target. -/
namespace Classification.General.PreFast.FastGraph
open Matched Chain
open PreTerminal (Mark Seen Event)
variable {b h g k r F l i j q d n t K L U N W M lo hi u v s H T Y : Nat}
  {allow : Int → Prop} {p A π : Int} {x y : Nat → Nat} {c a e : Mark}

open PreTerminal (Stage Record Stable gap gap_mono)

structure Rules (b h g L : Nat) (allow : Int → Prop) (P : Mark → Prop) : Prop where
  wide : Wide b h g L allow
  data : ∃ A U, Stage b g A allow L U h ∧ Stable b g allow L U h ∧
    ∀ c, Record b g allow L U h c → P c

def Continued (b h n lo : Nat) (x : Nat → Nat) (P : Mark → Prop) :=
  ∃ t c, lo≤t ∧ t≤n*b^h ∧ P c ∧ t+c.lead=n*b^h ∧
    x t+c.miss=(n-1)*b^(h+1)+c.gain ∧ 4*c.miss≤b^(h+1)

theorem Run.after_low {P : Mark → Prop} (run : Run b h g L allow lo (n*b^h) x)
    (rules : Rules b h g L allow P) (small : n≤b) (pos : 2≤i) (le : i+3≤n)
    (low : Low b h i lo x) (under : ∀ t, lo≤t → t<n*b^h → x t<b^(h+2)) :
    10*x (n*b^h)≤(10*(i+2)+3*b)*b^(h+1) ∨ Continued b h n lo x P := by
  have fit := Nat.mul_le_mul_right (b^(h+1)) (by omega : i-1≤i+2)
  rw [Nat.add_mul (10*(i+2)),Nat.mul_assoc 10]
  by_cases high : (i-1)*b^(h+1)≤x (n*b^h)
  case neg => exact .inl (by omega)
  have clock := Nat.mul_le_mul_right (b^h) (by omega : i≤n)
  obtain ⟨l,p,ord,start,path,ok,phase,top,back⟩ :=
    run.strip pos (by omega) clock low high under
  rw [← Nat.sub_mul] at ord path phase top back
  obtain ⟨A,U,st,stable,data⟩ := rules.data
  rcases rules.wide.third st stable (by omega : 3≤n-i) (by omega)
      ord start path ok phase top with small'|large
  · left
    have time : i*b^h+(n-i)*b^h=n*b^h := by
      rw [← Nat.add_mul,Nat.add_sub_of_le (by omega : i≤n)]
    have state := (back _ ord (Nat.le_refl _)).2
    rw [time] at state
    have eq : (i+2)*b^(h+1)=(i-1)*b^(h+1)+3*b^(h+1) := by
      rw [← Nat.add_mul,show i-1+3=i+2 by omega]
    rw [Nat.add_mul] at small'
    omega
  right
  obtain ⟨t,c,left,right,present,time,value⟩ := large
  have cut : i*b^h+(n-i)*b^h=n*b^h := by
    rw [← Nat.add_mul,Nat.add_sub_of_le (by omega : i≤n)]
  have widen : (n-1)*b^(h+1)=(i-1)*b^(h+1)+(n-i)*b^(h+1) := by
    rw [← Nat.add_mul,show i-1+(n-i)=n-1 by omega]
  have state := back t left right
  have loss := Nat.le_trans present.1 (gap_mono b U (by omega : h+1≤h+2))
  have := st.small
  exact ⟨i*b^h+t,c,state.1,by omega,data c present,by omega,by omega,by omega⟩

theorem Run.rebound (run : Run b h g L allow lo (n*b^h) x) {P : Mark → Prop}
    (top : n≤b) (pos : 2≤n) (high : Continued b h n lo x P) :
    (n-1)*b^(h+1)≤x (n*b^h)+b^(h+1) := by
  obtain ⟨t,c,l,u,_,_,v,small⟩ := high
  exact Sync.saved run.base run.keep u run.stop
    (Nat.le_mul_of_pos_left _ (by omega : 0<n-1))
    (Nat.mul_le_mul_right _ (by omega)) (by omega) (run.path.restrict l (Nat.le_refl _))

end Classification.General.PreFast.FastGraph
