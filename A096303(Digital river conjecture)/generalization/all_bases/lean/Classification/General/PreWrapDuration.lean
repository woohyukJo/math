import Classification.General.PreWrapUniform

/-! Exclude a second hit from a reset at an arbitrary time. At most one extra complete clock cell is charged. -/
namespace Classification.General.PreFast.Sync.Grid
open Mass Matched LinePortion LinePrice DigitBand PreDelay
variable {b k j u v d i w a h g K q t l x y : Nat} {allow : Int → Prop} {A p : Int} {z : Weight}

theorem Bounds.duration (hb : 128≤b) (all : Bounds b k g allow)
    {s : Bool} {f : Nat → Nat}
    (valid : Valid b q 0 (v+1) x y s) (fee : a≤q) (small : a≤b)
    (ord : l≤t) (last : t≤b^(k+1)) (span : t≤l+v*b^k) (init : f l≤x*b^(k+1))
    (run : ExactPortion b (g+a:Nat) l t f) (ok : allow p)
    (norm : PortionPhase b (g+a:Nat) l t f p) : f t<y*b^(k+1) := by
  by_cases eq : l=t
  · subst t
    exact Nat.lt_of_le_of_lt init (Nat.mul_lt_mul_of_pos_right valid.2.2.1
      (Nat.pow_pos (by omega)))
  have pos := Nat.pow_pos (n:=k) (by omega : 0<b)
  let i := l/b^k
  let j := min b (i+(v+1))
  have low : i*b^k≤l := Nat.div_mul_le_self _ _
  have endAt : l<(i+1)*b^k := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  rw [Nat.pow_succ'] at last
  have ht : i<b := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have lim : t≤j*b^k := by
    unfold j
    by_cases le : b≤i+(v+1)
    · rwa [Nat.min_eq_left le]
    rw [Nat.min_eq_right (by omega),show i+(v+1)=i+1+v by omega,Nat.add_mul];omega
  exact all small (valid.sub hb (by unfold j;omega : i<j) (Nat.min_le_left _ _)
    (Nat.min_le_right _ _) fee) low ord lim init run ok norm

theorem Bounds.block (hb : 128≤b) (all : Bounds b k g allow)
    {s : Bool} {f : Nat → Nat}
    (valid : Valid b q u v x y s) (fee : a≤q) (small : a≤b)
    (first : u*b^k≤l) (ord : l≤t) (last : t≤v*b^k)
    (init : f l≤x*b^(k+1)) (run : ExactPortion b (g+a:Nat) l t f)
    (ok : allow p) (norm : PortionPhase b (g+a:Nat) l t f p) :
    f t<y*b^(k+1) :=
  all small (valid.cheaper hb fee) first ord last init run ok norm

end Classification.General.PreFast.Sync.Grid
