import Classification.OctalRestartHold
namespace Classification.Octal.Restart
open Ascend Speed

variable {m a i x : Nat}

theorem available (hm : 3≤m) (ha : 1≤a) (time : i≤8^(m+1)) (top : 7*8^m≤x) :
    ∃ t z, t≤9 ∧ (m=3 → t≤4) ∧ 7*8^m≤z ∧ Path (a+1) i x (8^(m+1)+t) z := by
  obtain ⟨V,S,f,ctl⟩ := control m (by omega)
  obtain ⟨y,le,path⟩ := hold hm ha ctl time top
  by_cases tiny : m=3
  · subst m
    have := ctl.three rfl
    obtain ⟨t,z,h,up,q⟩ := tinyReturn ha (by omega : 7*8^3≤y+1+49)
    exact ⟨t,z,by omega,by omega,up,path.trans q⟩
  by_cases hit : 7*8^m≤y
  · exact ⟨0,y,by decide,by omega,hit,path⟩
  let r := 7*8^m-1-y
  have gr : 7*8^m-1-r=y := by unfold r;omega
  obtain ⟨j,z,prog,lim,_,up,q⟩ := Speed.after (pairSeven hm ha) ctl (show r≤V by unfold r;omega)
  rw [gr] at q
  refine ⟨j-8^(m+1),z,by omega,by omega,up,?_⟩
  rw [Nat.add_sub_of_le (Nat.le_of_lt prog)]
  exact path.trans q

set_option maxHeartbeats 1000000 in
theorem shortStart : (List.range 5).all (fun t => Speed.check (26-t) t 0)=true := by
  decide +kernel

theorem speed64 {c t : Nat} (hc : 8≤c) (ht : t≤4) (x : Nat) :
    ∃ j y, j≤64 ∧ 512≤y ∧ Path c t x j y := by
  have g := shortStart
  rw [List.all_eq_true] at g
  obtain ⟨i,z,h,up,r⟩ := Speed.sound (V:=2) (C:=0) hc (by omega) (by omega)
    (Nat.dvd_zero _) (Nat.zero_le x) (g t (List.mem_range.mpr (by omega)))
  rw [Nat.mul_zero,Nat.zero_add,Nat.zero_add] at r
  obtain ⟨j,v,lim,high,p⟩ := onLine hc (by omega : i≤8^2) up
  exact ⟨j,v,lim,high,r.trans p⟩

theorem runUp (hm : 3≤m) (ha : 1≤a) (time : i≤8^(m+1)) (top : 7*8^m≤x) :
    ∃ t y, t≤8^(m-1) ∧ 8^(m+1)≤y ∧ Path (a+1) i x (8^(m+1)+t) y := by
  obtain ⟨t,z,lim,tiny,high,p⟩ := available hm ha time top
  let U := 8^(m+1)
  let B := 7*8^m
  have s : O.s U=1 := O.powSum _
  have q : O.s B=7 := sevenSum m
  have bound : ∃ j y, j≤8^(m-1) ∧ 8^m≤y ∧ Path (a+7) t (z-B) j y := by
    by_cases eq : m=3
    · have := speed64 (by omega : 8≤a+7) (tiny eq) (z-B)
      rw [eq]
      exact this
    obtain ⟨j,y,l,b,r⟩ := speedEight (by omega : 8≤a+7)
      (show 3≤m-1 by omega) lim (z-B)
    rw [← Nat.pow_succ',show (m-1).succ=m by omega] at b
    exact ⟨j,y,l,b,r⟩
  obtain ⟨j,y,hj,hy,r⟩ := bound
  have price : a+7+O.s U=a+1+O.s B := by omega
  have cd : 8^(m-1) ∣ U := Nat.pow_dvd_pow 8 (by omega)
  have pd : 8^m ∣ B := Nat.dvd_mul_left _ _
  obtain ⟨k,w,hk,up,g⟩ := translate price (fun _ => prefixDigits cd)
    (fun _ => prefixDigits pd) r hj hy
  rw [Nat.add_sub_of_le (show B≤z from high)] at g
  have lo := g.order
  have goal : U≤w := by unfold B at up;unfold U;rw [Nat.pow_succ];omega
  refine ⟨k-U,w,by omega,goal,?_⟩
  change Path _ _ _ (U+(k-U)) _
  rw [Nat.add_sub_of_le (by omega : U≤k)]
  exact p.trans g

end Classification.Octal.Restart
