import Classification.General.PreNetRoof

/-! An image containing a bounded-gap subsequence of inputs gives a metric net outside a sparse set of outputs. The radius is fixed before the observation interval. -/
namespace Classification.General.PreNearby.Spread

variable {b B n m e D i j k H L M N R x y w u t l : Nat} {f g : Nat → Int}
  {X Y : Nat → Nat → Int}

namespace Model
variable (P : Model b n)

variable {s p A T J : Nat} {F : Int → Prop}

theorem fit (hb : 2≤b) (k J N : Nat) (hk : 0<k) :
    ∃ C, ∀ p T, C*(p+1)<T → ∃ s>N, P.lower≤b^s ∧ 4*k*(J*(p+1))≤b^s ∧
      32*k*b^s≤T ∧ T+2*b^s ≤ b^s*b^s := by
  let q := 32*k
  let g := q*b
  let H := b^N+P.lower+4*k*J+g+2
  have hq : 0<q := by unfold q;omega
  have hg : q≤g := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨g*H,?_⟩
  intro p T ok
  rw [Nat.mul_assoc] at ok
  have grow := Nat.le_mul_of_pos_right H (by omega : 0<p+1)
  have large : q≤T := by
    have := Nat.le_mul_of_pos_right g (show 0<H*(p+1) from Nat.mul_pos (by unfold H;omega) (by omega))
    omega
  obtain ⟨s,_,l,u⟩ := bracket hb (N:=0) (h:=T/q)
    (by rw [Nat.pow_zero,Nat.le_div_iff_mul_le hq,Nat.one_mul];exact large)
  rw [Nat.le_div_iff_mul_le hq,Nat.mul_comm] at l
  rw [Nat.div_lt_iff_lt_mul hq,Nat.pow_succ] at u
  have short : T<g*b^s := by unfold g;rw [show q*b*b^s=b^s*b*q by ac_rfl];exact u
  have depth : H*(p+1)<b^s := Nat.lt_of_mul_lt_mul_left (Nat.lt_trans ok short)
  have start := Nat.lt_of_le_of_lt grow depth
  unfold H at start
  have power : N<s := by
    apply Nat.lt_of_not_ge;intro le
    have := Nat.pow_le_pow_right (by omega : 0<b) le
    omega
  have fee := Nat.mul_le_mul_right (p+1) (show 4*k*J≤H by unfold H;omega)
  rw [Nat.mul_assoc (4*k)] at fee
  have side := Nat.mul_le_mul_right (b^s) (show g+2≤b^s by omega)
  rw [Nat.add_mul] at side
  exact ⟨s,power,by omega,by omega,l,by omega⟩

theorem cover_chunk (z : Nat) (n : Nat) (F : Int → Prop) :
    ∃ xs : List Nat, xs.length=chunk F z n ∧
      ∀ v, z≤v → v<z+n → F v → v∈xs := by
  obtain ⟨xs,len,all⟩ := cover (fun i => F (z+i)) n
  refine ⟨xs.map (fun i => z+i), by rw [List.length_map];exact len,?_⟩
  intro v l r ok
  apply List.mem_map.mpr
  refine ⟨v-z,all _ (by omega) ?_,by omega⟩
  rwa [show (z:Int)+↑(v-z)=v by omega]

theorem image (hb : 2≤b) (hk : 0<k) (seeds : P.Seeds F N) :
    ∃ L, Rare b k (fun v => holes F L v) := by
  obtain ⟨J,bound'⟩ := P.bound hb
  obtain ⟨L,inside⟩ := P.interior hb (k:=4*k) (by omega) seeds
  obtain ⟨C,get⟩ := P.fit hb k J N hk
  refine ⟨L,C,?_⟩
  intro A T p top long
  obtain ⟨s,hs,low,sm,width,short⟩ := get p T long
  let B := b^s
  have big : 2≤B := Nat.le_trans hb (by
    simpa using Nat.pow_le_pow_right (by omega : 0<b) (by omega : 1≤s))
  let x := A/B*B
  let m := T/B+2
  have a : x≤A ∧ A<x+B := by
    have := Nat.div_add_mod A B
    have := Nat.mod_lt A (by omega : 0<B)
    unfold x;rw [Nat.mul_comm];omega
  have d : T+B≤m*B ∧ m*B≤T+2*B := by
    have := Nat.div_add_mod T B
    have := Nat.mod_lt T (by omega : 0<B)
    unfold m;rw [Nat.add_mul,Nat.mul_comm (T/B)];omega
  have large : B≤k*B := Nat.le_mul_of_pos_left _ hk
  rw [Nat.mul_assoc] at width
  change 32*(k*B)≤T at width
  change T+2*B≤B*B at short
  have lim : x+m*B≤3*b^p := by omega
  have z := P.roof hk (by omega : 0<s) (bound' p) low sm big
    (show b^s ∣ x from Nat.dvd_mul_left _ _) lim (Nat.le_trans d.2 short) (inside s hs)
  obtain ⟨xs,len,all⟩ := cover_chunk x (m*B) (holes F L)
  refine ⟨xs,?_,fun v l r ok => all v (by omega) (by omega) ok⟩
  rw [← len,Nat.mul_assoc 4 k,Nat.mul_assoc 4 k,Nat.mul_left_comm k 4] at z
  change 4*(k*xs.length)≤2*(m*B)+4*(4*(k*B)) at z
  omega
end Model

end Classification.General.PreNearby.Spread
