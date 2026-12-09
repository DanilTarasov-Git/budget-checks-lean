import Audit
namespace Budget
set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def wide : List Nat := [
  93864100, 93894100, 94244100, 94407100, 94437100, 94907100, 95257100, 95287100, 95637100,
  95707100, 96177100, 96527100, 96557100, 96907100, 96937100, 97407100, 97757100,
  97787100, 98137100, 98378100, 98408100, 98878100, 99228100, 99258100, 99608100,
  99678100, 100148100, 100498100, 100528100, 100878100, 100908100, 101378100, 101728100,
  101758100, 102108100, 102271100, 102301100, 102771100, 103121100, 103151100, 103501100,
  103571100, 104041100, 104391100, 104421100, 104771100, 104801100, 105271100, 105575000]

def narrow : List Nat := [
  98878100, 99228100, 99258100, 99608100, 99678100, 100148100, 100498100, 100528100,
  100595000]

/-- Two fully affordable four-project prefixes with equal total cost
    leave exactly the same residual problem for every possible tail. -/
theorem prefix_equiv (a b c d u v money : Nat) (tail : List Nat)
    (fits : a + b + c + d ≤ money) (same : a + d = u + v) :
    fund (a :: b :: c :: d :: tail) money =
    fund (u :: b :: c :: v :: tail) money := by
  have ha : a ≤ money := by omega
  have hu : u ≤ money := by omega
  have hb : b ≤ money - a := by omega
  have hb' : b ≤ money - u := by omega
  have hc : c ≤ money - a - b := by omega
  have hc' : c ≤ money - u - b := by omega
  have hd : d ≤ money - a - b - c := by omega
  have hv : v ≤ money - u - b - c := by omega
  have rem : money - a - b - c - d = money - u - b - c - v := by omega
  simp only [fund, if_pos ha, if_pos hu, if_pos hb, if_pos hb',
    if_pos hc, if_pos hc', if_pos hd, if_pos hv, rem]

def joint (x y : Nat) :=
  fund (x :: 1275000 :: 23844500 :: y :: after651) 498668200

def band (x y : Nat) : Prop :=
  18905000 ≤ x ∧ x ≤ 20895000 ∧ 94620000 ≤ y ∧ y ≤ 104580000

theorem reduce_pair {x y : Nat} (h : band x y) :
    joint x y = result (x + y - 19900000) := by
  unfold band at h
  exact prefix_equiv x 1275000 23844500 y 19900000 (x+y-19900000)
    498668200 after651 (by omega) (by omega)

theorem block_bound {a b z n : Nat} (stops : List Nat)
    (ok : check result b a stops = true)
    (bound : stops.all (fun r => decide (loss (result r) ≤ n)) = true)
    (lo : a ≤ z) (hi : z ≤ b) : loss (result z) ≤ n := by
  obtain ⟨r, mem, eq⟩ := complete before651 after651 498668200 b z stops a ok lo hi
  simp only [List.all_eq_true, decide_eq_true_eq] at bound
  unfold result
  rw [eq]
  exact bound r mem

theorem joint_upper {x y : Nat} (h : band x y) : loss (joint x y) ≤ 67 := by
  rw [reduce_pair h]
  unfold band at h
  exact block_bound (a:=93625000) (b:=105575000) wide
    (by decide) (by decide) (by omega) (by omega)

theorem fixed_lighting {x : Nat} (h : band x 99600000) :
    loss (joint x 99600000) ≤ 26 := by
  rw [reduce_pair h]
  unfold band at h
  exact block_bound (a:=98605000) (b:=100595000) narrow
    (by decide) (by decide) (by omega) (by omega)

theorem sharp :
    loss (joint 19900000 98000000) = 67 ∧
    loss (joint 20828101 99600000) = 26 := by decide

/-- A confirmed estimate is fixed at baseline. For every tolerance from
    26 through 66 the unique minimum is to confirm lighting alone. -/
def sufficient (pin244 pin651 : Bool) (t : Nat) : Prop :=
  ∀ x y, band x y → (pin244 = true → x = 19900000) →
    (pin651 = true → y = 99600000) → loss (joint x y) ≤ t

theorem review_iff (a b : Bool) (t : Nat) (low : 26 ≤ t) (high : t < 67) :
    sufficient a b t ↔ b = true := by
  constructor
  · intro valid
    apply Classical.byContradiction
    intro no
    have bad := valid 19900000 98000000 (by unfold band; omega)
      (fun _ => rfl) (fun h => False.elim (no h))
    rw [sharp.1] at bad
    omega
  · intro yes x y inside _ hy
    have eq := hy yes
    subst y
    exact Nat.le_trans (fixed_lighting inside) low

#print axioms joint_upper
#print axioms fixed_lighting
#print axioms sharp
#print axioms review_iff
end Budget
