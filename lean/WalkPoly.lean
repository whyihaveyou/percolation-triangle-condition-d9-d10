import PercolationIR.WalkCore

/-! Natural coefficients in ascending degree order. Trailing zeros are allowed.
Only evaluation uses real numbers. The coefficient operations reduce in the kernel. -/

namespace PercolationIR.WalkPoly

noncomputable def ev (P : List ℕ) (x : ℝ) : ℝ :=
  match P with
  | [] => 0
  | a :: A => (a : ℝ) + x * ev A x

def plus (P Q : List ℕ) : List ℕ :=
  match P, Q with
  | [], B => B
  | a :: A, [] => a :: A
  | a :: A, b :: B => (a + b) :: plus A B

def scale (c : ℕ) (P : List ℕ) : List ℕ :=
  match P with
  | [] => []
  | a :: A => (c * a) :: scale c A

/-- Multiply by `x + c`, keeping the empty polynomial empty. -/
def lin (c : ℕ) (P : List ℕ) : List ℕ :=
  match P with
  | [] => []
  | a :: A => (c * a) :: plus (a :: A) (scale c A)

/-- Horner substitution of `x + 1` for `x`. -/
def shift (P : List ℕ) : List ℕ :=
  match P with
  | [] => []
  | a :: A => plus [a] (lin 1 (shift A))

/-- Compare coefficients with zero padding on either side. -/
def below (P Q : List ℕ) : Bool :=
  match P, Q with
  | [], _ => true
  | a :: A, [] => decide (a ≤ 0) && below A []
  | a :: A, b :: B => decide (a ≤ b) && below A B

theorem ev_nil (x : ℝ) : ev [] x = 0 := rfl

theorem ev_zero (P : List ℕ) : ev P 0 = ((P.headD 0 : ℕ) : ℝ) := by
  cases P <;> simp [ev, List.headD]

theorem ev_plus (P Q : List ℕ) (x : ℝ) : ev (plus P Q) x = ev P x + ev Q x := by
  induction P generalizing Q with
  | nil => simp [plus, ev_nil]
  | cons a A ih =>
    cases Q with
    | nil => simp [plus, ev_nil]
    | cons b B =>
      rw [plus, ev, ih, ev, ev, Nat.cast_add]
      ring

theorem ev_scale (c : ℕ) (P : List ℕ) (x : ℝ) : ev (scale c P) x = (c : ℝ) * ev P x := by
  induction P with
  | nil => simp [scale, ev_nil]
  | cons a A ih =>
    rw [scale, ev, ih, ev, Nat.cast_mul]
    ring

theorem ev_lin (c : ℕ) (P : List ℕ) (x : ℝ) : ev (lin c P) x = (x + c) * ev P x := by
  cases P with
  | nil => simp [lin, ev_nil]
  | cons a A =>
    rw [lin, ev, ev_plus, ev_scale, ev, Nat.cast_mul]
    ring

theorem ev_shift (P : List ℕ) (x : ℝ) : ev (shift P) x = ev P (x + 1) := by
  induction P with
  | nil => rfl
  | cons a A ih =>
    rw [shift, ev_plus, ev_lin, ih, ev, ev_nil, ev, Nat.cast_one, mul_zero, add_zero]

theorem ev_nonneg (P : List ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ev P x := by
  induction P with
  | nil => exact le_rfl
  | cons a A ih => exact add_nonneg (Nat.cast_nonneg a) (mul_nonneg hx ih)

theorem ev_le {P Q : List ℕ} (h : below P Q = true) {x : ℝ} (hx : 0 ≤ x) :
    ev P x ≤ ev Q x := by
  induction P generalizing Q with
  | nil => exact ev_nonneg Q hx
  | cons a A ih =>
    cases Q with
    | nil =>
      simp only [below, Bool.and_eq_true, decide_eq_true_eq] at h
      have ht := ih h.2
      rw [ev_nil] at ht
      rw [ev_nil, ev, Nat.eq_zero_of_le_zero h.1, Nat.cast_zero, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos hx ht
    | cons b B =>
      simp only [below, Bool.and_eq_true, decide_eq_true_eq] at h
      exact add_le_add (Nat.cast_le.mpr h.1) (mul_le_mul_of_nonneg_left (ih h.2) hx)

end PercolationIR.WalkPoly
