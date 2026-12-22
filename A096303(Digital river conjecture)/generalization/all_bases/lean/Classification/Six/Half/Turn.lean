import Classification.Six.Half.Stage
import Classification.Six.Half.Base

namespace Classification.Six.Half

variable {n b c a d q l w i x j y t z I X J H T N : Nat}

/-- A path to an input in the first J+1 clocks of a translated word.
    Its local height is at least H. -/
def Turn (c i x I X J H : Nat) :=
  ∃ j v, j≤J ∧ H≤v ∧ Path c i x (I+j) (X+v)

theorem Turn.move (p : Turn c i x (d*6^n) (q*6^n) J H)
    (hn : 2≤n) (tag : One.Mark c i x) (co : balanced c a d q=true)
    (clk : clean d l=true) (space : clean q w=true) (fit : T≤l*6^n) (room : N≤w*6^n)
    (rule : ∀ {j v}, j≤J → H≤v → One.Mark a j v → Hit a j v T N) :
    Hit c i x (d*6^n+T) (q*6^n+N) := by
  obtain ⟨j,v,time,low,path⟩ := p
  exact (transfer hn co clk space fit room (pathMark path tag) (rule time low)).pre path

theorem Hit.lower (p : Hit c i x (d*6^n) (q*6^n)) (hn : 2≤n)
    (g : test b c d q=true) (drop : w+3≤q) :
    Turn c i x (d*6^n) (w*6^n) 0 0 := by
  obtain ⟨j,v,time,high,path⟩ := p
  obtain ⟨y,low,h⟩ := hold (row hn g) time high
  have hb : b≤1 := by simp only [test,Bool.and_eq_true,decide_eq_true_eq] at g;exact g.1.1.1
  have := room hn hb
  have bound := Nat.mul_le_mul_right (6^n) drop
  rw [Nat.add_mul] at bound
  exact ⟨0,y-w*6^n,by omega,by omega,by
    rw [Nat.add_zero,Nat.add_sub_of_le (by omega : w*6^n≤y)];exact path.trans h⟩

theorem fast (p : Turn c i x (d*6^n) (q*6^n) 0 0)
    (hn : 2≤n) (tag : One.Mark c i x) (co : balanced c 4 d q=true)
    (clk : clean d (l+1)=true) (space : clean q (6*l)=true) (pos : 0<l) :
    Hit c i x (d*6^n+(l*6^n+2)) (q*6^n+6*l*6^n) := by
  have sz : 36≤6^n := R.pow_mono hn
  apply p.move hn tag co clk space (by rw [Nat.succ_mul];omega) (Nat.le_refl _)
  intro j v time _ ph
  rw [Nat.mul_assoc 6]
  exact Fast.six (by decide) (div36 l hn) (Nat.mul_pos pos (by omega)) (by omega) (tagged ph)

theorem launch (hn : 2≤n) (time : i≤12) (low : q*6^n≤x) (tag : One.Mark c i x)
    (co : balanced c 6 0 q=true) (space : clean q (6*l)=true) (pos : 2≤l) :
    Hit c i x (l*6^n+2) (q*6^n+6*l*6^n) := by
  have sz : 36≤6^n := R.pow_mono hn
  have t : One.Mark c (0*6^n+i) (q*6^n+(x-q*6^n)) := by
    rw [Nat.zero_mul,Nat.zero_add,Nat.add_sub_of_le low];exact tag
  have a := scaleEq n co
  rw [Nat.zero_mul] at a t
  have m := mark (Nat.dvd_zero _) a t
  obtain ⟨j,y,h,z,p⟩ := boost time m (div36 l hn)
    (Nat.le_trans (by omega : 72≤2*6^n) (Nat.mul_le_mul_right _ pos))
  rw [← Nat.mul_assoc] at z
  have r := lift (I:=0) (fun t _ => by rw [Nat.zero_add,R.s_zero,Nat.zero_add])
    (fun _ hv => splitPrefix n space hv) a h z p
  rw [Nat.zero_add,Nat.zero_add,Nat.add_sub_of_le low] at r
  exact r

end Classification.Six.Half
