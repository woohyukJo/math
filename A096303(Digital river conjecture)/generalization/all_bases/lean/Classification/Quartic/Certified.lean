import Classification.Quartic.Full
import Classification.Quartic.Start
import Classification.Quartic.Small

namespace Classification.Octal.Quartic

theorem certified : DataOK := by
  have s := start
  have f := full
  simp only [List.all_eq_true,List.mem_range] at s f
  exact ⟨s,f⟩

theorem delay {h : Nat} (hh : 74≤h) : GateBound.FourthDelay h := fourth certified hh

end Classification.Octal.Quartic
