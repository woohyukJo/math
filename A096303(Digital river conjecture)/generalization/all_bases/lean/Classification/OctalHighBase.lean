import Classification.OctalEarlyBase
import Classification.OctalHighCopy

namespace Classification.Octal.High
open Ascend Envelope

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem checked : [1,2,4].all (fun q => Early.check 8192 963 0 q 2883)=true := by
  decide +kernel

theorem base : Claim 3 := by
  intro x near tag
  have member : phase 3 0 0 x∈[1,2,4] := by
    unfold Tagged octLabel at tag
    simp only [if_false,show ¬(2:Nat)=1 by decide] at tag
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    split at tag <;> first | omega | (split at tag <;> omega)
  obtain ⟨V,S,b,_,_,slack⟩ := near
  have cert := List.all_eq_true.mp checked _ member
  obtain ⟨j,y,lim,high,p⟩ :=
    Early.sound (by decide : 8192≤32768) (by decide : 0+963≤32768)
      (by omega : 2883≤x) cert
  exact ⟨j,y,by omega,high,p⟩

end Classification.Octal.High
