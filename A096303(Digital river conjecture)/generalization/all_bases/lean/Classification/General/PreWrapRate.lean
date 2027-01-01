import Classification.General.PreLongGrid
import Classification.General.PreDelayPrice

/-! Translate an arbitrary price increase and an arbitrary position prefix into one exact weight inequality. -/
namespace Classification.General.PreFast.Sync.Grid
open Mass Matched LinePortion LinePrice DigitBand PreDelay
variable {b k j u v d i w a h g K q t l x y : Nat} {allow : Int → Prop} {A p : Int} {z : Weight}

def shiftedRate (b q d : Nat) (z : Weight) : Rate :=
  ⟨G b z*z.q^q*z.n^d,T b z*z.n^q*z.q^d⟩

theorem tuned {z : Weight} (hb : 128≤b) (span : 5*((g:Int)-A)≤3*(b:Int))
    (cap : g≤b) (peak : LinearPeak b A K allow)
    (fast : ∀ c, Realizes b c 1 allow → (g:Int)≤c)
    (fit : Calibrated b j z) (hj : 3*b/5≤j) (q d : Nat) :
    Bound b z ((g:Int)+q-d) allow (shiftedRate b q d z) := by
  intro c v line
  let i := (c-((g:Int)+q-d)).toNat
  let k := (-(c-((g:Int)+q-d))).toNat
  have h := comparison hb (by omega : (g:Int)-A≤↑j) (by omega : (g:Int)≤b)
    (Int.le_refl _) peak fast fit line
  have moved := OrderedCharge.Compare.move (k:=i+q) (l:=k+d) fit.weight h
    (by unfold i k;omega)
  let R := PreDelay.level b z v
  change R.num*(z.n^i*z.q^k)*(T b z*z.n^q*z.q^d) ≤
    G b z*z.q^q*z.n^d*(R.den*(z.q^i*z.n^k))
  calc
    _ = R.num*T b z*z.n^(i+q)*z.q^(k+d) := by rw [Nat.pow_add,Nat.pow_add];ac_rfl
    _ ≤ R.den*G b z*z.q^(i+q)*z.n^(k+d) := moved
    _ = _ := by rw [Nat.pow_add,Nat.pow_add];ac_rfl


def Test (b q d u v w : Nat) (z : Weight) : Prop :=
  z.q^q*z.n^d*(before z b v-before z b u) <
    z.n^q*z.q^d*(geom z b-before z b w)

theorem check (hb : 128≤b) (hz : z.Valid) (fit : v≤b) (ord : u<v) (ok : Test b q d u v w z) :
    (shiftedRate b q d z).num*PreLong.Grid.time z b u v <
      (shiftedRate b q d z).den*PreLong.Grid.gain z b w := by
  have base : 2≤b := by omega
  have gp := geom_pos hz (by omega : 0<b)
  have tp := Nat.pow_pos (n:=b-1) hz.qpos
  have high := Nat.mul_lt_mul_of_pos_left ok (Nat.mul_pos gp tp)
  rw [PreLong.Grid.time,PreLong.Grid.one base hz fit,PreLong.Grid.one base hz (by omega),
    ← Nat.mul_sub,PreLong.Grid.gain]
  unfold shiftedRate
  dsimp only
  unfold G T
  apply Nat.lt_of_le_of_lt _ (Nat.lt_of_lt_of_le high _) <;> apply Nat.le_of_eq <;> ac_rfl

theorem exclusion (hb : 128≤b) (span : 5*((g:Int)-A)≤3*(b:Int))
    (cap : g≤b) (peak : LinearPeak b A K allow)
    (fast : ∀ c, Realizes b c 1 allow → (g:Int)≤c)
    (rot : ∀ k, 8≤k → Rotates (b^k) allow)
    (fit : Calibrated b j z) (hj : 3*b/5≤j)
    (ord : u<v) (time : v≤b) (width : w≤b) (cert : Test b q d u v w z) :
    ∃ N, ∀ k≥N, PreObserve.Exclusion b ((g:Int)+q-d) allow u v w k := by
  have le := Nat.le_mul_of_pos_left b (by omega : 0<b)
  rw [← Nat.pow_two] at le
  exact PreLong.Grid.exclusion hb fit.weight ord (by omega) width
    (check hb fit.weight time ord cert) rot (tuned hb span cap peak fast fit hj q d)

end Classification.General.PreFast.Sync.Grid
