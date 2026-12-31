import Classification.General.UnitTurn

/-!
Ordered certificates for excluding a hit of P by P/b + P/b².
The older job list supplies the inequalities except at bases 43 and 46.
At those two keys a smaller charge than the full speed request suffices.
Both additional tables below are proposals checked by kernel reduction.
-/
namespace Classification.General.UnitPrice

open OrderedCharge OrderedCharge.Batch Physical Physical.Post Launch

def Margin (b A j : Nat) :=
  (b^2+2*b)*(b-1)^j + (errorNum b A+4)*b^j ≤ b^2*b^j

def extra : List Job := [⟨43,14,2,12,1,15⟩,⟨46,15,2,13,1,16⟩]

def table43 : List (Nat × Nat) := [
  (14,2542431881502368122372452326852737447441516701273561094213049271206134819675572563330655533346611470901561930404372416278099814486263374615456707526277286315188124545801474383223095330068874711502552236704856115143729592639965186225374894764663561199778750355235053976773302939387373017510837794944406041657344),
  (28,2439772760522479354835258467698424812836245222698453368927251887116932368322826157371047553818188079648137009203683716156879818285759910578200334523979451711577150029137006063407495360010096981449676728636007022669839669469682547626547667065443129787991577220098509036329711676755080557635726913298826084220928)]

def table46 : List (Nat × Nat) := [
  (15,12070843614840720466865565679074226683535321457093798167407666404448441239586627046894576802101519427939332020202487795677227960145512090615163453253938099758834250079809387268158811672774892155788576537320000517213354734953246522846030544198026174442389376511203501341650633026060597690087364958937822813261741190244069139921502208),
  (30,11595700167260175831883701647288256450950663639481239111760462286908589613503809351584381506543336471024395128988949420234936793995681746821037702634662068009669672212099362482950927427457867065012964874934612412564584112531455872604045495115538192866101450177149082294996606766139528562286447389821445718389455212667250241112637440)]

theorem extra_ok : Verified extra := by
  unfold extra
  apply direct table43 (by decide +kernel)
  apply direct table46 (by decide +kernel)
  exact empty

def pool := extra ++ (directJobs ++ largeJobs)

def usable (r : Obstruction.Row) (d : Int) (a : Job) :=
  let j := (↑a.p-d).toNat
  a.b == r.b && a.x == r.x && a.ell == r.ell &&
    decide (d+(j:Int) ≤ a.p) &&
    decide ((a.b^2+2*a.b)*(a.b-1)^j +
      (errorNum a.b (a.table (fun _ _ => 0)).A+4)*a.b^j ≤ a.b^2*a.b^j)

def guards (r : Obstruction.Row) (D : Requests.Data) :=
  (List.range r.groups).all fun i =>
    !needed r i || !(postWidth D (next r i) == 3) || pool.any (usable r (D.C-1))

theorem checked : rows.all (fun u => guards u.1 u.2) = true := by decide +kernel

variable {r : Obstruction.Row} {D : Requests.Data} {i : Nat}

/-- The full set of data needed from the ordered search. -/
def Priced (r : Obstruction.Row) (d : Int) : Prop :=
  ∃ (T : OrderedCharge.Data) (j : Nat), Certificate r.b (cycle r) T ∧
    d+j ≤ T.p ∧ Margin r.b T.A j

theorem cover (large : Verified largeJobs) (mem : (r,D) ∈ rows) (hi : i < r.groups)
    (use : needed r i = true) (width : postWidth D (next r i) = 3) :
    Priced r (D.C-1) := by
  have all : Verified pool :=
    OrderedCharge.Batch.append extra_ok (OrderedCharge.Batch.append directJobs_verified large)
  have poolOk := List.all_eq_true.mp (List.all_eq_true.mp checked _ mem) i
    (List.mem_range.mpr hi)
  simp only [use,width,beq_self_eq_true,Bool.not_true,Bool.false_or,List.any_eq_true] at poolOk
  obtain ⟨a,key,fit⟩ := poolOk
  simp only [usable,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨hb,hx⟩,hl⟩,le⟩,margin⟩ := fit
  obtain ⟨H,ok⟩ := all _ key
  have test : check r (a.table H) a.j = true := by
    simpa only [check,Job.row,hb,hx,hl] using ok
  refine ⟨a.table H,_,(check_sound test).1,le,?_⟩
  rw [← hb]
  exact margin

end Classification.General.UnitPrice
