import Classification.Decimal.PairCycle.Sync.Data

namespace Classification.Decimal.PairCycle.Sync
open PairCycle.Sort (Phase tick W)
open Envelope (Track phase)

variable {a k T K e i : Nat} {y : Nat → Int}

private theorem lastRoom (big : 1111≤k) :
    9*k≤width k ∧ width k≤cap k ∧ cap k<W (9*k-1) ∧ W (9*k-1)<10^k := by
  have grow : 300*(k/40-1)+600<10^(k/40-1) := Reverse.growth D _ (by omega)
  have scale : 10^(k/40)=10*10^(k/40-1) := by
    rw [← Nat.pow_succ',show (k/40-1).succ=k/40 by omega]
  have up : 10^(k/40)≤10^(k/40+4) := D.pow_mono (by omega : k/40≤k/40+4)
  unfold width cap W
  exact ⟨by omega,by omega,D.double (by omega : k/40+4<(9*k-1)/45),
    D.powStrict (by omega : (9*k-1)/45<k)⟩

private theorem lastStamp (r : Ribbon k T K e y) (shape : T=a*10^k)
    (time : i≤10^k) (below : y (10^k-i)<(T:Int)) :
    Stamp 6 0 a i (dist T (y (10^k-i))) := by
  have pos := r.data.big
  have even : 2 ∣ 10^k :=
    Nat.dvd_trans (by decide : 2 ∣ 10^1) (Nat.pow_dvd_pow 10 (by omega))
  have mod : T%9=a%9 := by rw [shape,Nat.mul_mod,power,Nat.mul_one,Nat.mod_mod]
  have := power k
  have ph := r.phase (10^k-i) (by omega)
  refine ⟨.inr rfl,?_⟩
  unfold phase dist
  unfold Phase at ph
  split at ph <;> split <;> omega

/-- The distance from the pivot stays within one suffix, so the
    leading digit a-1 can be separated from the complement. -/
private theorem lastDigits {z : Int} (shape : T=a*10^k) (digit : 1≤a ∧ a≤9)
    (below : z<(T:Int)) (fit : dist T z<10^k) :
    D.s z.toNat+D.s (dist T z)+1=a+9*k := by
  let v := dist T z
  have split : D.s ((a-1)*10^k+(10^k-1-v))=D.s (a-1)+D.s (10^k-1-v) :=
    D.prefixSum _ k _ (by change 10^k-1-v<10^k;unfold v;omega)
  have comp : D.s (10^k-1-v)+D.s v=9*k := D.complement k v fit
  have first : (a-1)*10^k+10^k=T := by
    rw [← Nat.succ_mul,show (a-1).succ=a by omega,← shape]
  have eq : (a-1)*10^k+(10^k-1-v)=z.toNat := by
    unfold v dist at *
    omega
  rw [eq,D.small (a-1) (by change _<10;omega)] at split
  change D.s z.toNat+D.s v+1=a+9*k
  omega

private def LastTrack (k T a i : Nat) (z : Int) :=
  z<(T:Int) → ∃ j x, x≤width k ∧ Stamp 6 0 a j x ∧ Track 0 a j x i (dist T z)

private theorem lastPeak (big : 1111≤k) (pos : 1≤a) (time : i≤10^k) {z : Int}
    (track : LastTrack k T a i z) : dist T z≤cap k := by
  by_cases below : z<(T:Int)
  · obtain ⟨j,x,low,tag,p⟩ := track below
    exact (PairCycle.longFloor (by omega : 3≤k/40) (by omega : 2*(k/40)+10≤k)
      (.inr ⟨rfl,pos⟩) time low tag p).1
  unfold dist;omega

private theorem lastTrack (r : Ribbon k T K e y) (shape : T=a*10^k)
    (digit : 1≤a ∧ a≤9) (small : dist T (y (10^k))≤width k) (time : i≤10^k) :
    LastTrack k T a i (y (10^k-i)) := by
  have big := r.data.big
  obtain ⟨room,_,peak,fit⟩ := lastRoom big
  induction i with
  | zero =>
    intro below
    exact ⟨_,_,small,lastStamp r shape time below,.start⟩
  | succ i ih =>
    have old := ih (by omega)
    have bound := lastPeak big digit.1 (by omega : i≤10^k) old
    have pivot := r.data.range.1
    let z := y (10^k-i)
    let w := y (10^k-(i+1))
    have pos : 0≤z := by unfold z;unfold dist at bound;omega
    have step : w=z+D.s z.toNat+1-D.s (10^k-(i+1)) := by
      have h := r.step (10^k-(i+1)) (by omega)
      rw [tick,Nat.add_sub_cancel,show 10^k-(i+1)+1=10^k-i by omega,if_pos pos] at h
      exact h
    have cost : D.s (10^k-(i+1))+D.s i=9*k := by
      rw [show 10^k-(i+1)=10^k-1-i by omega]
      exact D.complement k i time
    intro below
    change w<(T:Int) at below
    by_cases high : (T:Int)≤z
    · refine ⟨_,_,?_,lastStamp r shape time below,.start⟩
      change dist T w≤width k
      unfold dist;omega
    have low : z<(T:Int) := by omega
    obtain ⟨j,x,hx,tag,p⟩ := old low
    have d := lastDigits shape digit low (by change dist T z<10^k;unfold z;omega)
    have eq : dist T w+D.s i+a=dist T z+D.s (dist T z) := by
      unfold dist at d ⊢
      omega
    refine ⟨j,x,hx,tag,.step p ?_ ?_⟩
    · change dist T w+D.s i+a≤dist T z+D.s (dist T z)+0
      omega
    change phase 0 a (i+1) (dist T w)=2*phase 0 a i (dist T z)%9
    have := residue i
    have := residue (dist T z)
    unfold phase;omega

theorem last {k T K e : Nat} {y : Nat → Int} (r : Ribbon k T K e y)
    (small : dist T (y (10^k))≤width k) :
    ∀ t≤10^k, -(W (9*k-1):Int)≤y t-(T:Int) ∧ y t-(T:Int)≤(W (9*k-1):Int) := by
  intro t ht
  obtain ⟨a,shape,digit⟩ : ∃ a, T=a*10^k ∧ 1≤a ∧ a≤9 := by
    rcases r.data.kind with h|h
    · exact ⟨1,by rw [Nat.one_mul];exact h.2.1,by decide⟩
    exact ⟨9,h.2.1,by decide⟩
  have track := lastTrack r shape digit small (by omega : 10^k-t≤10^k)
  rw [Nat.sub_sub_self ht] at track
  have bound := lastPeak r.data.big digit.1 (by omega : 10^k-t≤10^k) track
  have := lastRoom r.data.big
  have := r.high t (by omega)
  unfold dist at bound
  omega

end Classification.Decimal.PairCycle.Sync
