import Classification.OctalCellTables

namespace Classification.Octal.Cell

/-- The finite facts needed to start in the middle of a word
    or to restart with the credit of a spatial bin. -/
structure DataOK (a : Nat) : Prop where
  base : a=1 ∨ a=2
  starts : ∀ n≤64, startCheck a n=true
  blocks : ∀ j<127, fullCheck a j=true

/-- Prices here are measured in units of one ten-thousandth of the
    cell weight. A full input keeps its residue. A partial first word
    uses the envelope over every residue. -/
def Account (a b n x p : Nat) :=
  goal≤p ∨ ∃ f y u, x≤y ∧ y<4096 ∧ (f=false → x%7=y%7) ∧ u≤p ∧ run a f b n y u=true

variable {a b n x y p q : Nat}

theorem finish (ha : a=1 ∨ a=2) (g : Account a b 0 x p) :
    goal≤p ∨ fee a x≤p := by
  rcases g with h|⟨f,z,u,le,lim,_,price,check⟩
  · exact .inl h
  rw [run,decide_eq_true_eq] at check
  exact .inr (Nat.le_trans (feeMono ha le lim) (Nat.le_trans check price))

theorem starting (data : DataOK a) (len : n≤64) (hb : b<74) (lo : x≤88) :
    Account a b n x 0 := by
  have g := data.starts n len
  rw [startCheck,List.all_eq_true] at g
  exact .inr ⟨true,88,0,lo,by decide,by intro h;contradiction,Nat.le_refl _,
    g _ (List.mem_range.mpr hb)⟩

theorem full (data : DataOK a) (hb : b<74) (small : x<4096)
    (mem : q∈phases a) (eq : (x+b+q)%7=0) (low : fee a x<goal) :
    Account a b 64 x (fee a x) := by
  obtain ⟨j,hj,e,ne,above,_,lim⟩ := activeBin data.base small low
  have g := data.blocks j hj
  rw [fullCheck,Bool.or_eq_true,beq_iff_eq] at g
  have t := g.resolve_left ne
  simp only [List.all_eq_true,List.mem_range] at t
  have bound : round a j b q≤top a j := Nat.sub_le _ _
  exact .inr ⟨false,_,_,by unfold round;omega,Nat.lt_of_le_of_lt bound lim,
    by intro;unfold round;omega,Nat.le_of_eq e,t b hb q mem⟩

theorem advance (g : Account a b (n+1) x p)
    (bound : y+41≤x+O.s x+index b n) (phase : (y+41)%7=(2*x+index b n)%7) :
    goal≤p+half a (index b n) ∨
    (y<4096 ∧ Account a b n y (p+2*half a (index b n))) := by
  rcases g with paid|⟨f,z,u,le,lim,eq,price,test⟩
  · exact .inl (by omega)
  have high := majorant f le lim eq
  let v := ceiling f z+index b n
  have lo : y+41≤v := by unfold v;omega
  by_cases done : goal≤u
  · exact .inl (by omega)
  rw [run,if_neg done] at test
  change (if v<41 then true else if 4137≤v then decide (goal≤u+half a (index b n))
    else run a f b n (v-41) (u+2*half a (index b n)))=true at test
  rw [if_neg (by omega : ¬v<41)] at test
  by_cases over : 4137≤v
  · rw [if_pos over,decide_eq_true_eq] at test
    exact .inl (by omega)
  rw [if_neg over] at test
  refine .inr ⟨by omega,.inr ⟨f,v-41,_,by omega,by omega,?_,?_,test⟩⟩
  · intro h
    have same := eq h
    have residue := (shapeSpec lim).2.2.1
    subst f;unfold v at *;omega
  omega

end Classification.Octal.Cell
