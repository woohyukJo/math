import ZeroCycle.Short.Delay
namespace ZeroCycle.Short.Radix
variable (R : Radix)
local notation "D" => R.D
local notation "b" => R.b

theorem blockPhase {d j : Nat} (hd : d<b) :
    R.EqD ((d*b^j:Nat):Int) d := by
  have h := R.prefixSum d j 0 (R.pow_pos j)
  rw [Nat.add_zero,R.s_zero,Nat.add_zero,R.small _ hd] at h
  have t := R.digitPhase (d*b^j)
  rwa [h] at t

theorem trapBlock {l t n : Nat} {v : Nat → Nat} (hn : R.p₀≤n)
    (flow : R.Diagonal l t v) (ph : R.InPhase l t v) (init : v l ≤ R.trapH)
    (d : Nat) (hd : 1≤d) (hu : d≤D)
    (prior : l≤d*b^n → if d=1 then v (d*b^n)+R.Δ≤R.P else v (d*b^n)≤R.P+R.H) :
    ∀ i≤b^n, l≤d*b^n+i → d*b^n+i≤t →
      v (d*b^n+i) ≤ R.P+2*R.B ∧ (i=b^n → v (d*b^n+i) ≤ R.P+R.H) := by
  let Q := b^n
  let A := d*Q
  have dlt : d<b := by rw [R.base];omega
  have p := R.pBound
  have hb := R.Psize
  have hH := R.Hentry
  have h1 := R.Hbounds
  have h2 := R.Blarge
  have h3 := R.gapSize.2.2
  have clock (i : Nat) (h : i<Q) : R.s (A+i)=d+R.s i := by
    unfold A Q
    rw [R.prefixSum _ _ _ h,R.small d dlt]
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi lo up
    change v (A+i)≤_ ∧ (i=Q → v (A+i)≤_)
    by_cases low : v (A+i) < R.P
    · omega
    obtain ⟨j,hj,ji,e,high⟩ := latest (fun r => R.P ≤ v (A+r))
      (l:=l-A) (t:=i) (by change l ≤ A+i at lo;omega) (by omega)
    change l ≤ A+i at lo
    change A+i ≤ t at up
    have hja : l≤A+j := by omega
    have entry : v (A+j)≤R.P+R.H ∧ (d=1 → v (A+j)≤R.P+D*R.p₀) := by
      by_cases z : j=0
      · rw [z,Nat.add_zero] at hja ⊢
        have := prior hja
        change (if d=1 then v A+R.Δ≤R.P else v A≤R.P+R.H) at this
        split at this <;> omega
      by_cases f : j=l-A
      · rw [show A+j=l by omega]
        omega
      have e' := e.resolve_left f
      have prev := flow (A+(j-1)) (by omega) (by omega)
      rw [show A+(j-1)+1=A+j by omega] at prev
      have w := R.lowDigits R.p₀ (v (A+(j-1))) (by change _ < R.P;omega)
      rw [clock _ (by omega : j-1<Q)] at prev
      unfold F at prev
      omega
    let x := fun r => v (A+r)-R.P
    have x0 : x j ≤ R.H := by unfold x;omega
    have small (r : Nat) (a : j≤r) (k : r<i) : x r<R.P := by
      have t := (ih r k (by omega) (by change l≤A+r;omega) (by change A+r≤_;omega)).1
      change v (A+r)≤_ at t
      unfold x
      omega
    have align (r : Nat) (a : j≤r) (k : r≤i) : R.EqD (x r) ((r:Int)+d-1) := by
      have h := high r a k
      obtain ⟨m,u⟩ := ph (A+r) (by omega) (by omega)
      obtain ⟨q,y⟩ := R.blockPhase (j:=n) dlt
      obtain ⟨s,z⟩ := R.powPhase R.p₀
      change (A:Int)=_ at y
      change (R.P:Int)=_ at z
      exact ⟨q+m-s,by rw [Int.mul_sub,Int.mul_add];unfold x;omega⟩
    have step (r : Nat) (a : j≤r) (k : r<i) :
        x (r+1)+R.s r+d=R.F (x r)+2 := by
      have u := flow (A+r) (by omega) (by omega)
      rw [clock r (by change _<b^n;omega)] at u
      have s := R.prefixSum 1 R.p₀ _ (small r a k)
      rw [Nat.one_mul,R.small 1 R.nontriv] at s
      change R.s (R.P+x r)=_ at s
      have h := high r a (by omega)
      have h' := high (r+1) (by omega) (by omega)
      rw [show R.P+x r=v (A+r) by unfold x;omega] at s
      unfold F x at *
      rw [← Nat.add_assoc A r 1] at h' ⊢
      omega
    have done : x i ≤ 2*R.B ∧ (i=b^n → x i≤R.H) := by
      by_cases first : d=1
      · have eq : A=Q := by unfold A;rw [first,Nat.one_mul]
        have late : R.cutoff ≤ j := by
          apply R.delayed (Q:=A) _ _ flow ph init _ j _ hja (by omega) (high j (by omega) ji)
          · have r := R.blockPhase (j:=n) dlt
            change R.EqD A d at r
            rw [first] at r;exact r
          · intro r l
            rw [clock r (by omega),first]
          · intro g
            have f := prior g
            rw [if_pos first] at f
            exact f
          change i ≤ Q at hi
          omega
        refine R.longLag ?_ ?_ x0 (Or.inr ⟨late,by unfold x;omega⟩) ji (by omega)
        · intro r a k;have := step r a k;omega
        intro r a k
        have u := align r a k
        rwa [show (r:Int)+d-1=r by omega] at u
      apply R.longFlow (c:=d-2) R.Hcycle _ _ x0 ji (by omega)
      · intro r a k;have := step r a k;omega
      intro _ r a k
      have u := align r a k
      rwa [show (r:Int)+d-1=(r:Int)+(d-2:Nat)+1 by omega] at u
    unfold x Q at *
    omega

end ZeroCycle.Short.Radix
