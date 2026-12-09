import Lean

/- Fixed project order, including ties. One Boolean per project, in that order.
   Costs and available budgets are nonnegative integers. -/
namespace Budget

def fund : List Nat → Nat → List Bool
  | [], _ => []
  | c :: cs, b =>
    if c ≤ b then true :: fund cs (b - c)
    else false :: fund cs b

inductive Between : List Nat → List Nat → List Nat → Prop where
  | nil : Between [] [] []
  | cons {l m h : Nat} {ls ms hs : List Nat} :
      l ≤ m → m ≤ h → Between ls ms hs →
      Between (l :: ls) (m :: ms) (h :: hs)

/-- If cheap projects with ample funds and expensive projects with scarce
    funds give identical decisions, every intermediate instance agrees. -/
theorem corners {lo mid hi : List Nat} (hc : Between lo mid hi)
    {small b large : Nat} (h₁ : small ≤ b) (h₂ : b ≤ large)
    (same : fund lo large = fund hi small) :
    fund mid b = fund hi small := by
  induction hc generalizing small b large with
  | nil => rfl
  | @cons l m h ls ms hs lm mh _tail ih =>
    by_cases take : h ≤ small
    · have a : l ≤ large := by omega
      have d : m ≤ b := by omega
      simp only [fund, if_pos a, if_pos take, if_pos d, List.cons.injEq, true_and] at same ⊢
      exact ih (by omega) (by omega) same
    · have a : ¬ l ≤ large := by
        intro yes
        simp [fund, yes, take] at same
      have d : ¬ m ≤ b := by omega
      simp only [fund, if_neg a, if_neg take, if_neg d, List.cons.injEq, true_and] at same ⊢
      exact ih h₁ h₂ same

theorem fixed (xs : List Nat) : Between xs xs xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (Nat.le_refl _) (Nat.le_refl _) ih

/-- Vary the price immediately after a fixed prefix. -/
def prices (pre post : List Nat) (x : Nat) := pre ++ (x :: post)

theorem ordered (pre post : List Nat) {a x b : Nat} (ax : a ≤ x) (xb : x ≤ b) :
    Between (prices pre post a) (prices pre post x) (prices pre post b) := by
  induction pre with
  | nil => exact .cons ax xb (fixed post)
  | cons _ _ ih => exact .cons (Nat.le_refl _) (Nat.le_refl _) ih

def run (pre post : List Nat) (budget x : Nat) := fund (prices pre post x) budget

/-- Each inclusive block agrees at both ends. The next starts one unit later.
    The final block ends exactly at top. -/
def check (f : Nat → List Bool) (top : Nat) : Nat → List Nat → Bool
  | start, [] => start == top + 1
  | start, stop :: rest =>
    decide (start ≤ stop) && (f start == f stop) && check f top (stop + 1) rest

/-- A representative in the list reproduces the full decision vector for
    every price. Consequently any function of that vector can be evaluated
    exhaustively on the representatives. -/
theorem complete (pre post : List Nat) (budget top x : Nat)
    (ends : List Nat) (start : Nat)
    (ok : check (run pre post budget) top start ends = true)
    (lo : start ≤ x) (hi : x ≤ top) :
    ∃ r ∈ ends, run pre post budget x = run pre post budget r := by
  induction ends generalizing start with
  | nil =>
    simp [check] at ok
    omega
  | cons stop rest ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨_, same⟩, tail⟩ := ok
    by_cases inside : x ≤ stop
    · exact ⟨stop, by simp, corners (ordered pre post lo inside)
        (Nat.le_refl budget) (Nat.le_refl budget) same⟩
    · obtain ⟨r, mem, eq⟩ := ih (stop+1) tail (by omega)
      exact ⟨r, List.mem_cons_of_mem _ mem, eq⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

-- Generated from the pinned aggregate table. Zero-based slot 3 is project 651.
def before651 : List Nat := [
  19900000, 1275000, 23844500]
def after651 : List Nat := [
  45500000, 9000000, 32478000, 6929600, 82250000, 4000000, 3500000, 22790000, 10000000,
  76500000, 4000000, 18450000, 3000000, 12500000, 9750000, 53040000, 77000000, 14864000,
  7000000, 26000000, 53521400, 99000000, 3893000, 6500000, 19329200, 6000000, 2500000,
  17439500, 12000000, 8220000, 99656400, 7000000, 30800000, 4600000, 9000000, 22000000,
  56400000, 3148400, 1230000, 2909000, 1200000, 18764400, 35000000, 5550000, 20000000,
  18000000, 20060000, 3400000, 380000, 14500000, 22000000, 43500000, 66000000, 62662000,
  33660000, 3500000, 12500000, 3680000, 3053500, 39500000, 96000000, 7960000, 19178000,
  70000000, 11720000, 4000000, 4772000, 23000000, 22000000, 5000000, 11911400, 22760000,
  9000000, 10000000, 8717000, 3000000, 69150000, 2400000, 8000000, 7200000, 44100000, 2370000,
  4000000, 19890000, 10000000, 85000000, 6550000, 27600000, 900000, 6003000, 3000000,
  29000000, 6700000, 92100000, 95000000, 1000000, 1250000, 2190000, 2250000, 1200000, 3015000,
  2580000, 6290000, 6250000, 7200000, 21000000, 350000, 2300000, 39999200, 5134000, 5250000,
  2300000, 1650000, 2970000, 2355000, 5410000, 3858000]
def recorded : List Bool := [
  true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
  true, true, true, true, false, false, false, true, false, false, false, true, false, false,
  false, true, false, false, false, false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false, false, false, false, false, false,
  false, false, false, false, false, false, false, false, false, false, false, false, false,
  false]
def ends : List Nat := [
  94907100, 95257100, 95287100, 95637100, 95707100, 96177100, 96527100, 96557100, 96907100,
  96937100, 97407100, 97757100, 97787100, 98137100, 98378100, 98408100, 98878100, 99228100,
  99258100, 99608100, 99678100, 100148100, 100498100, 100528100, 100878100, 100908100,
  101378100, 101728100, 101758100, 102108100, 102271100, 102301100, 102771100, 103121100,
  103151100, 103501100, 103571100, 104041100, 104391100, 104421100, 104580000]
def result := run before651 after651 498668200

theorem district (x : Nat) (lo : 94620000 ≤ x) (hi : x ≤ 104580000) :
    ∃ r ∈ ends, result x = result r := by
  apply complete before651 after651 498668200 104580000 x ends 94620000 _ lo hi
  decide

theorem baseline : result 99600000 = recorded := by decide

/-- A synthetic ballot approving projects 1184 and 1921. -/
def covered (x : Nat) : Bool :=
  ((result x).get? 22 == some true) || ((result x).get? 30 == some true)

theorem missed_loss :
    covered 99600000 = true ∧ covered 94620000 = true ∧
    covered 104580000 = true ∧ covered 98000000 = false := by decide

-- Counts by projected approval pattern, built externally from the archive.
-- Slots refer to zero-based positions in the fixed priority order.
def patterns : List (List Nat × Nat) := [
  ([22],25), ([30],24), ([21,22],6), ([26],5), ([22,42,44],4),
  ([21,30],2), ([22,44],2), ([22,42],2), ([21,22,44],1),
  ([22,30],1), ([22,52],1), ([21,22,30,44],1), ([30,42],1),
  ([21,22,30,52],1), ([22,30,44],1), ([21,22,52],1), ([26,52],1)]

def loss (w : List Bool) : Nat :=
  patterns.foldl (fun total row =>
    if row.1.any (fun i => w.get? i == some true) then total else total + row.2) 0

theorem upper (x : Nat) (lo : 94620000 ≤ x) (hi : x ≤ 104580000) :
    loss (result x) ≤ 67 := by
  have bounded : ∀ r ∈ ends, loss (result r) ≤ 67 := by
    have h : ends.all (fun r => decide (loss (result r) ≤ 67)) = true := by decide
    simp only [List.all_eq_true, decide_eq_true_eq] at h
    exact h
  obtain ⟨r, mem, eq⟩ := district x lo hi
  rw [eq]
  exact bounded r mem

theorem attained :
    loss (result 98000000) = 67 ∧ loss (result 94620000) = 38 ∧
    loss (result 104580000) = 32 := by decide

-- Two independent increases of PLN 50, in grosz. The tail is unchanged.
def pairResult (a b : Nat) :=
  fund (a :: b :: 23844500 :: 99600000 :: after651) 498668200

theorem interaction :
    pairResult 19905000 1275000 = recorded ∧
    pairResult 19900000 1280000 = recorded ∧
    (pairResult 19905000 1280000).get? 30 = some false ∧
    recorded.get? 30 = some true := by decide

#print axioms interaction
#print axioms upper
#print axioms attained
#print axioms complete
#print axioms district
#print axioms baseline
#print axioms missed_loss
end Budget
