import Classification.General.PreMissTrack

/-! A miss on the launch tag fills a complete progression of
clock-one heights. Its order is determined by the height rather
than by the deadline of the passage under consideration. -/
namespace Classification.General.PreMiss
open PreTerminal PreTag Matched

variable {r : Obstruction.Row} {b L U i N a k : Nat} {p : Int}
    {x : Nat → Nat} {P : Mark → Prop} {c : Mark} {allow : Int → Prop}

theorem congruent (run : Run r.b a x p) (allowed : Group r i p)
    (fixed : Fixed r.b a (Group r i) L U N P)
    (tags : ∀ j, j%r.groups=i → ∃ c, Fiber r a P j c)
    (misses : ∀ c, P c → 0 < c.miss) : ∃ c, P c ∧ r.b-1 ∣ c.miss+x 0 := by
  obtain ⟨j,hj,rfl⟩ := allowed
  obtain ⟨c,⟨pc,tag⟩⟩ := tags j hj
  obtain ⟨lead,gain⟩ := key fixed pc misses
  have norm := run.phase (lo:=0) (hi:=0) 0 (Nat.le_refl _) (Nat.le_refl _)
  simp only [Chart.Normal,Chart.phase,Int.pow_zero,Int.one_mul] at norm
  rw [stamp,lead,roll,Int.pow_zero,Int.one_mul,label,Int.ofNat_emod] at tag
  have dif := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (norm.trans tag.symm)
  rw [show (↑(x 0):Int)-↑(0:Nat)+a-1-raw a c=↑(c.miss+x 0 : Nat)
    by unfold raw; omega,← Int.ofNat_emod] at dif
  exact ⟨c,pc,Nat.dvd_of_mod_eq_zero (by omega)⟩

theorem order (hb : 2 ≤ b) (run : Run b a x p)
    (positive : 0 < c.miss) (dv : b-1 ∣ c.miss+x 0) (large : H b N ≤ x 0) :
    ∃ k ≥ N, c.miss-1 < b^(k+1) ∧ x 1+(F b (c.miss-1)+2)=H b k+(b-1+a) := by
  obtain ⟨j,width,high⟩ := field hb positive dv
  unfold H at large
  have lt : N < j := Nat.lt_of_mul_lt_mul_left (by omega : (b-1)*N < (b-1)*j)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ j)
  have fit := width_fit hb (k+1)
  have step := run.path (lo:=0) (hi:=1) 0 (Nat.le_refl _) (by decide)
  rw [Chart.positive,digits_zero] at step
  have init : x 1=F b (x 0)+a := by
    change (↑(x 1):Int)=_ at step
    unfold F
    omega
  rw [Nat.mul_succ] at width high
  rw [Nat.mul_succ] at fit
  exact ⟨k,by omega,by omega,by unfold H; omega⟩

theorem matched (hb : 2 ≤ b) (fixed : Fixed b a allow L U N P)
    (misses : ∀ c, P c → 0 < c.miss) (run : Run b a x p)
    (pc : P c) (hk : N ≤ k) (long : 3 ≤ b^k) (small : c.miss-1 < b^(k+1))
    (input : x 1+(F b (c.miss-1)+2)=H b k+(b-1+a)) :
    Aligned b k P x 1 := by
  obtain ⟨lead,gain⟩ := key fixed pc misses
  have pos := misses c pc
  obtain ⟨y,f,py,path,init,state,below⟩ := reference fixed misses hk pc
  have width : b*b^k=T b k+b^k := by
    rw [T,← Nat.succ_mul,show (b-1).succ=b by omega]
  have window : Window b a k c f :=
    ⟨by omega,by rwa [lead,gain,Nat.sub_zero,Nat.add_zero],
      by rw [lead,Nat.sub_zero]; exact path.restrict (Nat.le_refl _) (by omega)⟩
  have clock := window.missed hb lead gain (by omega) small input
  have endpt := finish (q:=0) (m:=b-1) (t:=1) hb run path below rfl (by omega)
    (by rw [Nat.zero_mul,Nat.zero_add]; exact clock)
  have size : Y b k+b^(k+1)=b*b^(k+1) := by
    rw [Y,← Nat.succ_mul,show (b-1).succ=b by omega]
  change f (b*b^k)=Y b k+x (1*b^k) at endpt
  exact ⟨y,py,by rw [Nat.one_mul (b^(k+1))]; omega⟩

theorem beginAt (hb : 128 ≤ r.b) (onset : r.b ≤ N)
    (fixed : Fixed r.b a (Group r i) L U N P)
    (tags : ∀ j, j%r.groups=i → ∃ c, Fiber r a P j c)
    (misses : ∀ c, P c → 0 < c.miss) (run : Run r.b a x p) (allowed : Group r i p)
    (large : H r.b N ≤ x 0) : ∃ k ≥ N, Aligned r.b k P x 1 := by
  have base : 2 ≤ r.b := by omega
  obtain ⟨c,pc,dv⟩ := congruent run allowed fixed tags misses
  obtain ⟨k,hk,small,input⟩ := order base run (misses c pc) dv large
  have := pow_grows base k
  exact ⟨k,hk,matched base fixed misses run pc hk (by omega) small input⟩

end Classification.General.PreMiss
