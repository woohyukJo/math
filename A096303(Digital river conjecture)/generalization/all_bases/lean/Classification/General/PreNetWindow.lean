import Classification.General.PreNetEnergy

/-! Centered indicators of individual digits in a complete interval. -/
namespace Classification.General.PreNearby.Spread

variable {b B n m e D i j k H L M N R x y : Nat} {f g : Nat → Int}
  {X Y : Nat → Nat → Int}

def digit (D i x : Nat) := x/D^i%D
def fee (D d i x : Nat) : Int := if digit D i x=d then D else 0
def centered (D d i x : Nat) := fee D d i x-1

theorem split_sum (h : D^(i+1) ∣ B) (f : Nat → Int) :
    total f B = total (fun u => total (fun d =>
      total (fun v => f (u*D^(i+1)+d*D^i+v)) (D^i)) D) (B/D^(i+1)) := by
  have eq := total.blocks f (B/D^(i+1)) (D^(i+1))
  rw [Nat.div_mul_cancel h] at eq
  rw [eq]
  apply total.congr
  intro u _
  have m := total.blocks (fun t => f (u*D^(i+1)+t)) D (D^i)
  rw [← Nat.pow_succ' (n:=i)] at m
  simpa only [Nat.add_assoc] using m

theorem one (hb : 0 < D) (hi : n < D) (hv : y < D^i) (x : Nat) :
    digit D i (x*D^(i+1)+n*D^i+y)=n := by
  have pos : 0 < D^i := Nat.pow_pos hb
  rw [digit,Nat.pow_succ',← Nat.mul_assoc,← Nat.add_mul,Nat.mul_comm _ (D^i),
    Nat.mul_add_div pos,Nat.div_eq_of_lt hv,Nat.add_zero,Nat.mul_comm x,Nat.mul_add_mod,
    Nat.mod_eq_of_lt hi]

theorem selected (hb : 0 < D) (h : D^(i+1) ∣ B) (hd : n < D) (f : Nat → Int) :
    total (fun v => fee D n i v*f v) B =
      total (fun u => ↑D*total (fun v => f (u*D^(i+1)+n*D^i+v)) (D^i)) (B/D^(i+1)) := by
  rw [split_sum h]
  apply total.congr
  intro u _
  let a := (D:Int)*total (fun v => f (u*D^(i+1)+n*D^i+v)) (D^i)
  refine Eq.trans ?_ ((single D n a).trans (if_pos hd))
  apply total.congr
  intro d index
  split
  · rename_i eq
    subst d
    unfold a
    rw [← total.mul]
    exact total.congr fun v hv => by rw [fee,one hb hd hv,if_pos rfl]
  rename_i ne
  have z : total (fun _ => (0:Int)) (D^i)=0 := by simp [total.const]
  exact Eq.trans (total.congr (fun v hv => by rw [fee,one hb index hv,if_neg ne,Int.zero_mul])) z

theorem mask (hb : 0 < D) (h : D^(i+1) ∣ B) (hd : n < D)
    (f : Nat → Int) (lower : ∀ x y, x%D^i=y%D^i → f x=f y) :
    total (fun v => f v*centered D n i v) B = 0 := by
  have same (u d : Nat) :
      total (fun v => f (u*D^(i+1)+d*D^i+v)) (D^i)= total f (D^i) := by
    apply total.congr
    intro v _
    apply lower
    rw [Nat.pow_succ',← Nat.mul_assoc,← Nat.add_mul,Nat.mul_comm _ (D^i),Nat.mul_add_mod]
  have no : total (fun v => fee D n i v*f v) B = total f B := by
    rw [selected hb h hd,split_sum h f]
    simp only [same,total.const]
  have eq (v : Nat) : f v*centered D n i v=fee D n i v*f v-f v := by
    rw [centered,Int.mul_sub,Int.mul_one,Int.mul_comm]
  simp only [eq,total.sub,no,Int.sub_self]

theorem balanced (hb : 0 < D) (size : D^N ∣ B) (hd : n < D) :
    Balanced B D N (centered D n) := by
  constructor
  · intro i _ v
    unfold centered fee
    split <;> omega
  intro i j sep hj
  apply mask hb (Nat.dvd_trans (Nat.pow_dvd_pow _ hj) size) hd
  intro x y eq
  have value (t : Nat) : digit D i t=t%D^(i+1)/D^i := by
    rw [digit,Nat.pow_succ,Nat.mod_mul_right_div_self]
  have sub := Nat.pow_dvd_pow D (show i+1 ≤ j from sep)
  rw [centered,centered,fee,fee,value,value,← Nat.mod_mod_of_dvd x sub,
    ← Nat.mod_mod_of_dvd y sub,eq]

theorem swap (hb : 0 < D) (h : D^(i+1) ∣ B) (hd : n+1 < D)
    (step : ∀ t, t < B → digit D i t=n → f t ≤ g (t+D^i)) :
    total (fun v => (1+centered D n i v)*f v) B ≤
      total (fun v => (1+centered D (n+1) i v)*g v) B := by
  simp only [centered,show ∀ a:Int,1+(a-1)=a by intro;omega]
  rw [selected hb h (Nat.lt_of_succ_lt hd),selected hb h hd]
  apply total.mono
  intro u hu
  apply Int.mul_le_mul_of_nonneg_left _ (Int.ofNat_nonneg _)
  apply total.mono
  intro v hv
  have lo := Nat.mul_le_mul_right (D^(i+1)) hu
  rw [Nat.succ_mul,Nat.div_mul_cancel h] at lo
  have hi := Nat.mul_le_mul_right (D^i) (Nat.lt_of_succ_lt hd)
  rw [Nat.succ_mul,← Nat.pow_succ',Nat.succ_eq_add_one] at hi
  rw [Nat.succ_mul,show u*D^(i+1)+(n*D^i+D^i)+v=u*D^(i+1)+n*D^i+v+D^i by omega]
  exact step _ (by omega) (one hb (Nat.lt_of_succ_lt hd) hv u)

end Classification.General.PreNearby.Spread
