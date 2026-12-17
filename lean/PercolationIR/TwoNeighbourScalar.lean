import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Two deleted neighbours, scalar estimates

Equations (1) and (3) of `work/icm-goal-2026-12-16/two-neighbour.md`.
`X` is susceptibility and `h, ℓ` are the two normalized deleted volumes.
`v, T` bound the neighbour probability `ν` and the ordered pair quantity `S`.
The six original rows use the BK product sum. The four `Polygon` rows use
the expected vertex count of selected paths. Each bound on `S` must refer
to the same quantity as the corresponding instance of `Model`.
-/
noncomputable section
namespace PercolationIR.TwoNeighbourScalar

/-- The pair charge, for the sum over *ordered* pairs. -/
def charge (p S : ℝ) : ℝ := p^2 * S / 2

/-- Basic signs, the definition of `ν`, and the three inequalities (1). -/
structure Model (X n p h ℓ ε ν S : ℝ) : Prop where
  positive : 0 < X
  ell_nonneg : 0 ≤ ℓ
  detour_nonneg : 0 ≤ ε
  neighbour : ν = p + (1 - p) * ε
  star : X⁻¹ ≤ 1 - n * p * h + charge p S * ℓ
  single : ℓ ≤ 1 - 2 / n * (1 - X⁻¹ - charge p S * ℓ)
  detour : 1 - h ≤ p * (1 - ε) * h + ε * ℓ

def Ranges (n p v T : ℝ) : Prop :=
  4 ≤ n ∧ 0 ≤ p ∧ p < 1 ∧ v ≤ 1 ∧ 0 ≤ T

/-- Upper bound on the probability of connection with the direct bond closed. -/
def t (p v : ℝ) : ℝ := (v - p) / (1 - p)

/-- The lower bound on `h` at an upper bound `u` on `ℓ`. -/
def H (p v u : ℝ) : ℝ := (1 - t p v * u) / (1 + p * (1 - t p v))

def R (n p v T u : ℝ) : ℝ := 1 - n * p * H p v u + charge p T * u

def step (n p v T u : ℝ) : ℝ := 1 - 2 / n * (1 - R n p v T u - charge p T * u)

/-- The exact sequence (3), with `H` and `R` evaluated at `c ... j`. -/
def c (n p v T : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => step n p v T (c n p v T j)

variable {X n p h ℓ ε ν S v T u L : ℝ}

private theorem two_div_nonneg (b : Ranges n p v T) : 0 ≤ 2 / n :=
  div_nonneg (by norm_num) (le_trans (by norm_num : (0 : ℝ) ≤ 4) b.1)

/-- Cross multiplication factors the comparison into
`(t - ε) * ((1 + p) * u - p) ≥ 0`. No sign assumption on `h` is needed. -/
theorem Model.h_lower (m : Model X n p h ℓ ε ν S) (b : Ranges n p v T)
    (hν : ν ≤ v) (hu : ℓ ≤ u) (hf : 1 - 2 / n ≤ u) : H p v u ≤ h := by
  obtain ⟨hn, hp, hp1, hv, _⟩ := b
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) hn
  have h2 : 2 / n ≤ 1 / 2 := (div_le_iff₀ hn0).mpr (by linarith only [hn])
  have half : 1 / 2 ≤ u := by linarith only [h2, hf]
  have hs : p ≤ (1 + p) * u := by
    linarith only [hp1, mul_le_mul_of_nonneg_left half (add_nonneg zero_le_one hp)]
  have he : ε ≤ t p v := by
    rw [m.neighbour] at hν
    apply (le_div_iff₀ (sub_pos.mpr hp1)).mpr
    linarith only [hν]
  have ht : t p v ≤ 1 := (div_le_one (sub_pos.mpr hp1)).mpr (sub_le_sub_right hv p)
  have denom (s : ℝ) (hs1 : s ≤ 1) : 0 < 1 + p * (1 - s) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hp (sub_nonneg.mpr hs1))
  have de := denom ε (he.trans ht)
  unfold H
  refine le_trans (b := (1 - ε * u) / (1 + p * (1 - ε))) ?_ ?_
  · apply (div_le_div_iff₀ (denom _ ht) de).mpr
    linarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hs)]
  · apply (div_le_iff₀ de).mpr
    linarith only [m.detour, mul_le_mul_of_nonneg_left hu m.detour_nonneg]

/-- One step also propagates the floor needed for the next detour comparison. -/
theorem Model.advance (m : Model X n p h ℓ ε ν S) (b : Ranges n p v T)
    (hν : ν ≤ v) (hS : S ≤ T) (hu : ℓ ≤ u) (hf : 1 - 2 / n ≤ u) :
    H p v u ≤ h ∧ X⁻¹ ≤ R n p v T u ∧
      ℓ ≤ step n p v T u ∧ 1 - 2 / n ≤ step n p v T u := by
  have hh := m.h_lower b hν hu hf
  have h2 := two_div_nonneg b
  obtain ⟨hn, hp, _, _, hT⟩ := b
  have hnp := mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 4) hn) hp
  have ha : 0 ≤ charge p T := div_nonneg (mul_nonneg (sq_nonneg p) hT) (by norm_num)
  have hpair : charge p S * ℓ ≤ charge p T * u :=
    mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS (sq_nonneg p))
      (by norm_num : (0 : ℝ) ≤ 2)) hu m.ell_nonneg ha
  have hr : X⁻¹ ≤ R n p v T u := m.star.trans (add_le_add
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hh hnp) 1) hpair)
  refine ⟨hh, hr, m.single.trans ?_, ?_⟩
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (sub_le_sub (sub_le_sub_left hr 1) hpair) h2) 1
  · have hr0 := (inv_pos.mpr m.positive).le.trans hr
    have hu0 := mul_nonneg ha (m.ell_nonneg.trans hu)
    exact sub_le_sub_left (mul_le_of_le_one_right h2
      ((sub_le_self _ hu0).trans (sub_le_self _ hr0))) 1

/-- Any number of iterations, starting with the usual deletion bound. -/
theorem Model.recurrence (m : Model X n p h ℓ ε ν S) (b : Ranges n p v T)
    (hν : ν ≤ v) (hS : S ≤ T) (h0 : ℓ ≤ 1) (j : ℕ) :
    ℓ ≤ c n p v T j ∧ 1 - 2 / n ≤ c n p v T j ∧
      H p v (c n p v T j) ≤ h ∧ X⁻¹ ≤ R n p v T (c n p v T j) := by
  have bounds (i : ℕ) : ℓ ≤ c n p v T i ∧ 1 - 2 / n ≤ c n p v T i := by
    induction i with
    | zero => exact ⟨h0, sub_le_self _ (two_div_nonneg b)⟩
    | succ i ih => exact (m.advance b hν hS ih.1 ih.2).2.2
  obtain ⟨hu, hf⟩ := bounds j
  have s := m.advance b hν hS hu hf
  exact ⟨hu, hf, s.1, s.2.1⟩

/-! Work in the deficit `1 - u`. This keeps the numeric proof from duplicating
all the earlier fractions at every occurrence of `u` in the next step. -/

def gain (n p v T : ℝ) : ℝ := 2 / n * (n * p * H p v 1 - 2 * charge p T)

def slope (n p v T : ℝ) : ℝ :=
  2 / n * (n * p * (t p v / (1 + p * (1 - t p v))) + 2 * charge p T)

theorem step_affine (n p v T u : ℝ) :
    step n p v T u = 1 - (gain n p v T + slope n p v T * (1 - u)) := by
  unfold step R gain slope H
  ring1

/-- For the six rows even `ℓ ≤ 1` follows from (1). Apply the step at `u = ℓ`
if `ℓ > 1`, then use the slope bound. -/
theorem Model.initial (m : Model X n p h ℓ ε ν S) (b : Ranges n p v T)
    (hν : ν ≤ v) (hS : S ≤ T) (ha : 0 ≤ gain n p v T) (hb : slope n p v T < 1) :
    ℓ ≤ 1 := by
  apply le_of_not_gt
  intro hl
  have hf := (sub_le_self 1 (two_div_nonneg b)).trans hl.le
  have hu := (m.advance b hν hS (le_refl ℓ) hf).2.2.1
  rw [step_affine] at hu
  linarith only [hu, ha, mul_pos (sub_pos.mpr hb) (sub_pos.mpr hl)]

/-- Factor the length-four geometric sum before substituting the input data. -/
theorem c_four (n p v T : ℝ) :
    c n p v T 4 = 1 - gain n p v T * (1 + slope n p v T) * (1 + slope n p v T ^ 2) := by
  simp only [c, step_affine]
  ring1

/-- Purely numerical obligations. The last test uses the exact fourth iterate. -/
def Checks (n p v T L : ℝ) : Prop :=
  Ranges n p v T ∧ 0 ≤ gain n p v T ∧ slope n p v T < 1 ∧
    R n p v T (c n p v T 4) < 1 / L

theorem Model.lower (m : Model X n p h ℓ ε ν S) (hν : ν ≤ v) (hS : S ≤ T)
    (test : Checks n p v T L) : L < X := by
  obtain ⟨b, ha, hb, hr⟩ := test
  have h0 := m.initial b hν hS ha hb
  have hi := (m.recurrence b hν hS h0 4).2.2.2
  apply lt_of_one_div_lt_one_div m.positive
  rw [one_div X]
  exact hi.trans_lt hr

/-! The six original rows from `two-neighbour.md`. Here `bkSum` is the sum
of `t⁰(eᵢ,z) * t⁰(eⱼ,z)` over ordered `i ≠ j` and `z ≠ 0`. -/

theorem seven_entry_data : Checks 14 0.077849 0.085844934119 8.548534 55.17949 := by
  norm_num [Checks, Ranges, c_four, gain, slope, R, H, t, charge]

theorem eight_entry_data : Checks 16 0.067355 0.073403877883 7.029123 103.48356 := by
  norm_num [Checks, Ranges, c_four, gain, slope, R, H, t, charge]

theorem seven_harmonic_data : Checks 14 (1/13) 0.084616282141 7.879516344143 37.38856 := by
  norm_num [Checks, Ranges, c_four, gain, slope, R, H, t, charge]

theorem eight_harmonic_data : Checks 16 (1/15) 0.072156443929 6.428538310989 57.61646 := by
  norm_num [Checks, Ranges, c_four, gain, slope, R, H, t, charge]

theorem nine_harmonic_data : Checks 18 (1/17) 0.062948282238 5.625037740299 81.05998 := by
  norm_num [Checks, Ranges, c_four, gain, slope, R, H, t, charge]

theorem ten_harmonic_data : Checks 20 (1/19) 0.055849885449 5.123810130645 107.62509 := by
  norm_num [Checks, Ranges, c_four, gain, slope, R, H, t, charge]

variable {bkSum : ℝ}

theorem seven_entry (m : Model X 14 0.077849 h ℓ ε ν bkSum)
    (hν : ν ≤ 0.085844934119) (hS : bkSum ≤ 8.548534) : 55.17949 ≤ X :=
  (m.lower hν hS seven_entry_data).le

theorem eight_entry (m : Model X 16 0.067355 h ℓ ε ν bkSum)
    (hν : ν ≤ 0.073403877883) (hS : bkSum ≤ 7.029123) : 103.48356 ≤ X :=
  (m.lower hν hS eight_entry_data).le

theorem seven_harmonic (m : Model X 14 (1/13) h ℓ ε ν bkSum)
    (hν : ν ≤ 0.084616282141) (hS : bkSum ≤ 7.879516344143) : 37.38856 ≤ X :=
  (m.lower hν hS seven_harmonic_data).le

theorem eight_harmonic (m : Model X 16 (1/15) h ℓ ε ν bkSum)
    (hν : ν ≤ 0.072156443929) (hS : bkSum ≤ 6.428538310989) : 57.61646 ≤ X :=
  (m.lower hν hS eight_harmonic_data).le

theorem nine_harmonic (m : Model X 18 (1/17) h ℓ ε ν bkSum)
    (hν : ν ≤ 0.062948282238) (hS : bkSum ≤ 5.625037740299) : 81.05998 ≤ X :=
  (m.lower hν hS nine_harmonic_data).le

theorem ten_harmonic (m : Model X 20 (1/19) h ℓ ε ν bkSum)
    (hν : ν ≤ 0.055849885449) (hS : bkSum ≤ 5.123810130645) : 107.62509 ≤ X :=
  (m.lower hν hS ten_harmonic_data).le

/-!
## First open paths

Use `nu_upper` and `length_sum_upper` from `work/icm-goal-2026-12-16/polygon-seed.json`.
For each ordered pair of distinct neighbours let `Pᵢⱼ` be the selected first
open path between them in the punctured graph, empty if disconnected.
`lengthSum` is the sum of `E[|V(Pᵢⱼ)|]` over those pairs, counting both
endpoints of each nonempty path. Both the star and single-direction bounds
in `Model` must hold with this `lengthSum`. No identification with `bkSum`
or bound on the BK product sum is used here.
-/
section Polygon

variable {lengthSum : ℝ}

theorem Polygon.seven_data : Checks 14 (1/13) 0.084504917332 7.133623483092 40.44059 := by
  norm_num [Checks, Ranges, c_four, gain, slope, R, H, t, charge]

theorem Polygon.seven (m : Model X 14 (1/13) h ℓ ε ν lengthSum)
    (hν : ν ≤ 0.084504917332) (hLength : lengthSum ≤ 7.133623483092) : 40.44059 < X :=
  m.lower hν hLength Polygon.seven_data

theorem Polygon.eight_data : Checks 16 (1/15) 0.072095391003 5.921036603128 61.32394 := by
  norm_num [Checks, Ranges, c_four, gain, slope, R, H, t, charge]

theorem Polygon.eight (m : Model X 16 (1/15) h ℓ ε ν lengthSum)
    (hν : ν ≤ 0.072095391003) (hLength : lengthSum ≤ 5.921036603128) : 61.32394 < X :=
  m.lower hν hLength Polygon.eight_data

theorem Polygon.nine_data : Checks 18 (1/17) 0.062911852310 5.241531228627 85.38955 := by
  norm_num [Checks, Ranges, c_four, gain, slope, R, H, t, charge]

theorem Polygon.nine (m : Model X 18 (1/17) h ℓ ε ν lengthSum)
    (hν : ν ≤ 0.062911852310) (hLength : lengthSum ≤ 5.241531228627) : 85.38955 < X :=
  m.lower hν hLength Polygon.nine_data

theorem Polygon.ten_data : Checks 20 (1/19) 0.055826726899 4.815175284518 112.55560 := by
  norm_num [Checks, Ranges, c_four, gain, slope, R, H, t, charge]

theorem Polygon.ten (m : Model X 20 (1/19) h ℓ ε ν lengthSum)
    (hν : ν ≤ 0.055826726899) (hLength : lengthSum ≤ 4.815175284518) : 112.55560 < X :=
  m.lower hν hLength Polygon.ten_data

end Polygon
end PercolationIR.TwoNeighbourScalar
