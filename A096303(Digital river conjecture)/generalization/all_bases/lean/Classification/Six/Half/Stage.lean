import Classification.Six.Half.Lift
import Classification.Six.Half.Row

namespace Classification.Six.Half

variable {n c a d q l w i x j y t z : Nat}

/-- Prefix addition is checked only on the finitely many leading
    digits, even when the suffix length is unbounded. -/
def clean (q l : Nat) :=
  decide (q+l<46656) &&
  (List.range l).all fun v => decide (dig (q+v)=dig q+dig v)

theorem splitPrefix (n : Nat) (g : clean q l=true) {v : Nat} (lt : v<l*6^n) :
    R.s (q*6^n+v)=R.s (q*6^n)+R.s v := by
  simp only [clean,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at g
  have : 0<6^n := R.pow_pos n
  have small : v/6^n<l := (Nat.div_lt_iff_lt_mul this).mpr lt
  have rem : v%6^n<6^n := Nat.mod_lt _ this
  have eq : q*6^n+v=(q+v/6^n)*6^n+v%6^n := by
    rw [Nat.add_mul,Nat.add_assoc,Nat.mul_comm (v/6^n),Nat.div_add_mod]
  have h : R.s ((q+v/6^n)*6^n+v%6^n)=R.s (q+v/6^n)+R.s (v%6^n) :=
    R.prefixSum _ n _ rem
  have s : R.s v=R.s (v/6^n)+R.s (v%6^n) := R.splitDigit v n
  rw [eq,h,scaled,s,digEq (q+v/6^n) (by omega),digEq q (by omega),
    digEq (v/6^n) (by omega),g.2 _ small,Nat.add_assoc]

def Hit (c i x t z : Nat) := ∃ j y, j≤t ∧ z≤y ∧ Path c i x j y

theorem Hit.loosen {u v : Nat} (p : Hit c i x t z) (time : t≤u) (level : v≤z) :
    Hit c i x u v := by
  obtain ⟨j,y,h,b,r⟩ := p
  exact ⟨j,y,by omega,by omega,r⟩

theorem Hit.pre (p : Hit c j y t z) (r : Path c i x j y) : Hit c i x t z := by
  obtain ⟨k,v,h,b,u⟩ := p
  exact ⟨k,v,h,b,r.trans u⟩

def balanced (c a d q : Nat) :=
  decide (q<46656 ∧ d<46656 ∧ c+dig q=a+dig d)

theorem scaleEq (n : Nat) (g : balanced c a d q=true) :
    c+R.s (q*6^n)=a+R.s (d*6^n) := by
  simp only [balanced,decide_eq_true_eq] at g
  rw [scaled,scaled,digEq q g.1,digEq d g.2.1,g.2.2]

theorem div36 (q : Nat) (hn : 2≤n) : 36 ∣ q*6^n :=
  Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 6 hn) q

theorem transfer {T N : Nat} (hn : 2≤n) (co : balanced c a d q=true)
    (clk : clean d l=true) (space : clean q w=true) (fit : T≤l*6^n) (room : N≤w*6^n)
    (tag : One.Mark c (d*6^n+i) (q*6^n+x))
    (rule : One.Mark a i x → Hit a i x T N) :
    Hit c (d*6^n+i) (q*6^n+x) (d*6^n+T) (q*6^n+N) := by
  have eq := scaleEq n co
  obtain ⟨j,y,time,hit,p⟩ := rule (mark (Nat.dvd_trans (by decide : 4 ∣ 36) (div36 d hn)) eq tag)
  exact lift (fun t h => splitPrefix n clk (Nat.lt_of_lt_of_le h fit))
    (fun v h => splitPrefix n space (Nat.lt_of_lt_of_le h room)) eq time hit p

end Classification.Six.Half
