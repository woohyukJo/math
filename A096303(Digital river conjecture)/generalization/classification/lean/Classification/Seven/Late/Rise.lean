import Classification.Seven.Late.Copy
import Classification.Seven.Late.Regain
import Classification.Seven.Late.Local
import Classification.Seven.Late.Start

namespace Classification.Seven.Late
open Early (splitPrefix clean div49 scaled)

variable {m e i x : Nat}

/-- Use the first fresh prefix and then the level at six sevenths
    to enter the smaller signed comparison. -/
theorem rise (hm : 3≤m) (he : e≤1) (time : i≤7^m) (tag : Tagged 2 0 i x) :
    ∃ t y : Nat, t≤7^(m-1) ∧ 7^(m+1)≤y ∧ Run (m+2) e i x (7^(m+1)+t) y := by
  have sz : 343≤7^m := R.pow_mono hm
  obtain ⟨j,v,short,early,ph,p⟩ := start (by omega : 1≤m) he time tag
  obtain ⟨r,u,lim,ready,q⟩ := repair hm he short early ph
  have b := tagEnd tag (p.trans q)
  have cost : 2+R.s 0=1+R.s (7^m) := by rw [R.s_zero,show R.s (7^m)=1 from R.powSum m]
  have tt : Tagged 1 0 r u := Early.tagLift cost (by rw [Nat.zero_add];exact b)
  obtain ⟨k,z,clock,hit,path⟩ := Seven.exit (.inl rfl) tt (div49 6 (by omega : 2≤m))
    (by omega) (by omega)
  obtain ⟨l,w,endp,top,a⟩ := Early.lift (I:=7^m) (B:=0)
    (fun _ h => by
      have := splitPrefix m (by decide : clean 1 6=true) h
      rwa [Nat.one_mul] at this)
    (fun _ _ => by rw [Nat.zero_add,R.s_zero,Nat.zero_add]) cost clock hit path
  rw [Nat.zero_add] at a top
  have bigger : 7^(m+1)=7*7^m := Nat.pow_succ'
  obtain ⟨t,y,small,init,up,d⟩ := regain hm (by omega : l≤7^(m+1)) top
  have history := (p.trans q).trans (ofPath _ _ (a.trans d))
  have label := tagEnd tag history
  have co : 2+R.s (6*7^m)=7+R.s (7^(m+1)) := by
    rw [scaled,R.small 6 (by decide),show R.s (7^(m+1))=1 from R.powSum _]
  have localTag := Early.tagLift (x:=y-6*7^m) co (by rw [Nat.add_sub_of_le up];exact label)
  have shortScale : 7^(m-1)=49 → t≤2 := by
    intro eq
    by_cases done : m=3
    · exact init done
    have : 343≤7^(m-1) := R.pow_mono (by omega : 3≤m-1)
    omega
  obtain ⟨u,z,bound,grow,f⟩ := Fast.high (by decide : 7=7 ∨ 7=8)
    (Nat.pow_dvd_pow 7 (by omega : 2≤m-1)) (R.pow_pos _) small shortScale localTag
  have e1 : 7^m=7*7^(m-1) := by rw [← Nat.pow_succ',show (m-1).succ=m by omega]
  rw [← e1] at grow
  obtain ⟨s,v,final,high,b2⟩ := Early.lift
    (fun t ht => rightDigits (Nat.dvd_refl _) (by omega : t<7^(m+1)))
    (fun u hu => rightDigits (Nat.dvd_mul_left _ 6) hu) co bound grow f
  rw [Nat.add_sub_of_le up] at b2
  have := b2.order
  exact ⟨s-7^(m+1),v,by omega,by omega,by
    rw [Nat.add_sub_of_le (by omega : 7^(m+1)≤s)];exact history.trans (ofPath _ _ b2)⟩

end Classification.Seven.Late
