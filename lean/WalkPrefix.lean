import PercolationIR.WalkCore

/-! # Exact finite prefixes for the corner recurrence

`row d r` stores the masses scaled by `(2*d)^r`. The zero row is stored
sparsely, with zero as the default. `check d R` multiplies back every
quotient for rows 1 through R. `acc` uses the terms at times 0 through R-1.
All executable data and checks use only natural numbers, lists and booleans.
-/
namespace PercolationIR.WalkPrefix

/-- The real recurrence only constrains the columns from 0 through d. -/
structure Recurrence (d : ℕ) (a : ℕ → ℕ → ℝ) : Prop where
  initial : ∀ j ≤ d, a 0 j = if j = 0 then 1 else 0
  step : ∀ r j : ℕ, j ≤ d → (d : ℝ) * ((r : ℝ) + 1 + j) * a (r+1) j =
    ((r : ℝ) + 1) * (((d : ℝ) - j) * a r (j+1) + (j : ℝ) * a r (j-1))

def numer (d r j : ℕ) (u : List ℕ) : ℕ :=
  2 * (r+1) * ((d-j) * u[j+1]?.getD 0 + j * u[j-1]?.getD 0)

def row (d : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | r+1 => (List.range (d+1)).map fun j => numer d r j (row d r) / (r+1+j)

def cell (d r j : ℕ) : ℕ := (row d r)[j]?.getD 0

def check (d : ℕ) : ℕ → Bool
  | 0 => true
  | r+1 => check d r && (List.range (d+1)).all fun j =>
      (r+1+j) * cell d (r+1) j == numer d r j (row d r)

/-- Horner update for weights indexed by time, with common denominator `(2*d)^R`. -/
def acc (d : ℕ) (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => (2*d) * (acc d w r + w r * cell d r 0)

def plain (d R : ℕ) : ℕ := acc d (fun _ => 1) R
def weighted (d R : ℕ) : ℕ := acc d (fun r => r+1) R

/-- The two expected numerators are checked along with every row. -/
def verify (d R U W : ℕ) : Bool :=
  check d R && (plain d R == U) && (weighted d R == W)

variable {d R U W : ℕ} {a : ℕ → ℕ → ℝ}

theorem check_prev {r : ℕ} (h : check d (r+1) = true) : check d r = true := by
  rw [check, Bool.and_eq_true_iff] at h
  exact h.1

theorem check_le (h : check d R = true) {r : ℕ} (hr : r ≤ R) : check d r = true := by
  induction hr with
  | refl => exact h
  | step _ ih => exact ih (check_prev h)

/-- Exact integer recurrence extracted from the multiplication checks. -/
theorem cell_step {r j : ℕ} (h : check d (r+1) = true) (hj : j ≤ d) :
    (r+1+j) * cell d (r+1) j =
      2*(r+1)*((d-j)*cell d r (j+1) + j*cell d r (j-1)) := by
  rw [check, Bool.and_eq_true_iff, List.all_eq_true] at h
  exact eq_of_beq (h.2 j (List.mem_range.mpr (Nat.lt_succ_of_le hj)))

/-- The top column needs no value from the real recurrence at `d+1`:
its coefficient vanishes. The bottom column uses truncated subtraction. -/
theorem cell_eq (ha : Recurrence d a) (h : check d R = true) (j : ℕ) (hj : j ≤ d) :
    (cell d R j : ℝ) = a R j * (2*(d : ℝ))^R := by
  induction R generalizing j with
  | zero =>
    rw [ha.initial j hj]
    cases j <;> simp [cell, row]
  | succ r ih =>
    have prev := ih (check_prev h)
    have hx : ((d : ℝ) - j) * (cell d r (j+1) : ℝ) =
        ((d : ℝ) - j) * (a r (j+1) * (2*(d : ℝ))^r) := by
      rcases hj.eq_or_lt with he | hl
      · rw [he, sub_self, zero_mul, zero_mul]
      · rw [prev (j+1) hl]
    have he := congrArg Nat.cast (α := ℕ) (β := ℝ) (cell_step h hj)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_sub hj] at he
    rw [hx, prev (j-1) (Nat.sub_le _ _ |>.trans hj)] at he
    apply mul_left_cancel₀ (show (r : ℝ) + 1 + j ≠ 0 by positivity)
    rw [he, pow_succ]
    linear_combination -2 * (2*(d : ℝ))^r * ha.step r j hj

/-- A checked run gives every earlier row, and any natural-valued weights. -/
theorem acc_eq (ha : Recurrence d a) (h : check d R = true) (w : ℕ → ℕ) :
    (acc d w R : ℝ) = (∑ r ∈ Finset.range R, (w r : ℝ) * a r 0) * (2*(d : ℝ))^R := by
  induction R with
  | zero => simp [acc]
  | succ r ih =>
    rw [acc, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul,
      ih (check_prev h), cell_eq ha (check_prev h) 0 (Nat.zero_le d), Finset.sum_range_succ,
      pow_succ]
    ring

/-- Exact scaled prefixes, including the degenerate dimension zero. -/
theorem scaled_sums (ha : Recurrence d a) (h : check d R = true) :
    (∑ r ∈ Finset.range R, a r 0) * (2*(d : ℝ))^R = (plain d R : ℝ) ∧
    (∑ r ∈ Finset.range R, ((r : ℝ)+1) * a r 0) * (2*(d : ℝ))^R = (weighted d R : ℝ) := by
  constructor
  · simpa only [plain, Nat.cast_one, one_mul] using (acc_eq ha h (fun _ => 1)).symm
  · simpa only [weighted, Nat.cast_add, Nat.cast_one] using (acc_eq ha h (fun r => r+1)).symm

/-- A single boolean certificate identifies both rational sums. -/
theorem sums (ha : Recurrence d a) (hd : 0 < d) (h : verify d R U W = true) :
    (∑ r ∈ Finset.range R, a r 0) = (U : ℝ) / (2*(d : ℝ))^R ∧
    (∑ r ∈ Finset.range R, ((r : ℝ)+1) * a r 0) = (W : ℝ) / (2*(d : ℝ))^R := by
  simp only [verify, Bool.and_eq_true_iff, beq_iff_eq] at h
  have hn : (2*(d : ℝ))^R ≠ 0 := by positivity
  rw [eq_div_iff hn, eq_div_iff hn, ← h.1.2, ← h.2]
  exact scaled_sums ha h.1.1


/-- Read a time slice from a certificate that checks the whole prefix. -/
theorem verified_cell (ha : Recurrence d a) (h : verify d R U W = true)
    {r j : ℕ} (hr : r ≤ R) (hj : j ≤ d) :
    a r j * (2*(d : ℝ))^r = (cell d r j : ℝ) := by
  simp only [verify, Bool.and_eq_true_iff] at h
  exact (cell_eq ha (check_le h.1.1 hr) j hj).symm

/- The constants below are candidates only. Each `verify` theorem recomputes
both numerators and checks the divisions in the kernel. -/

def U9 : ℕ :=
  18930570208851948178538370447165320665597653189987419091316721198155855505108284649682147587267765675471409711552230153450595112889403194386963052610804051205609498785974041053984

def W9 : ℕ :=
  21982139836786485687927068822368705252296070831138831357686345209711993945085524511667117977942615932131695196933296813621763142545761412166407780652989278294665503608665658230688

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem verify9 : verify 9 142 U9 W9 = true := by decide +kernel

theorem sums9 (ha : Recurrence 9 a) :
    (∑ r ∈ Finset.range 142, a r 0) = (U9 : ℝ) / 18^142 ∧
    (∑ r ∈ Finset.range 142, ((r : ℝ)+1) * a r 0) = (W9 : ℝ) / 18^142 := by
  have he : 2 * ((9 : ℕ) : ℝ) = 18 := by norm_num
  simpa only [he] using sums ha (by decide) verify9

def U10 : ℕ :=
  20494555684431217590743738468726825404620257272354839599432736913269010296617871993926673443796412860816000000

def W10 : ℕ :=
  23319726490428210035435405314191830744488440826474788775316789460747669894124256198985398013074245152048000000

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem verify10 : verify 10 84 U10 W10 = true := by decide +kernel

theorem sums10 (ha : Recurrence 10 a) :
    (∑ r ∈ Finset.range 84, a r 0) = (U10 : ℝ) / 20^84 ∧
    (∑ r ∈ Finset.range 84, ((r : ℝ)+1) * a r 0) = (W10 : ℝ) / 20^84 := by
  have he : 2 * ((10 : ℕ) : ℝ) = 20 := by norm_num
  simpa only [he] using sums ha (by decide) verify10

end PercolationIR.WalkPrefix
